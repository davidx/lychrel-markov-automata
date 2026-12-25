# Portable Makefile for Lychrel Markov-Automata Research & Cloud Compute Suite
# Works out of the box on macOS (Apple Silicon / Intel) and Linux (x86_64 / arm64 Graviton).

CXX      ?= c++
PYTHON   ?= python3
UNAME_S  := $(shell uname -s)
UNAME_M  := $(shell uname -m)

ifeq ($(UNAME_M),arm64)
  ARCH_FLAGS ?= -mcpu=native
else ifeq ($(UNAME_M),aarch64)
  ARCH_FLAGS ?= -mcpu=native
else
  ARCH_FLAGS ?= -march=native
endif

CXXFLAGS ?= -O3 -std=c++20 -Wall -Wextra -Wno-unused-parameter -pthread $(ARCH_FLAGS)

BIN_DIR  := bin
DIST_DIR := dist

TARGETS := \
	$(BIN_DIR)/outer_shell \
	$(BIN_DIR)/gadget_prover \
	$(BIN_DIR)/symbolic_hunter \
	$(BIN_DIR)/dual_automaton_prover \
	$(BIN_DIR)/fermat_bases_test \
	$(BIN_DIR)/p2_family_sweep \
	$(BIN_DIR)/base10_p8_p9_sweep \
	$(BIN_DIR)/single_wire_prover \
	$(BIN_DIR)/period2_wire_prover \
	$(BIN_DIR)/stage3_flat128 \
	$(BIN_DIR)/factored_stage3 \
	$(BIN_DIR)/base10_factored_sweep

.PHONY: all verify reproduce-local cloud-p10 cloud-p11 cloud-p12 cloud-bases package clean

all: $(TARGETS)

$(BIN_DIR)/%: src/%.cpp | $(BIN_DIR)
	$(CXX) $(CXXFLAGS) $< -o $@

$(BIN_DIR):
	mkdir -p $(BIN_DIR)

# Fast (~30s) zero-dependency verification of all Lychrel base certificates + Theorems 1-5 over Q
verify:
	$(PYTHON) verify_certificates.py
	$(PYTHON) verify_theorems.py

# Fast workstation reproduction (~2 min on 10 cores, including Base-10 p1 <= 10!)
reproduce-local: all verify
	./$(BIN_DIR)/p2_family_sweep
	./$(BIN_DIR)/fermat_bases_test
	./$(BIN_DIR)/base10_p8_p9_sweep --p1-min 2 --p1-max 10 --outer-arena 1000000 --center-arena 4000000
	./$(BIN_DIR)/period2_wire_prover
	./$(BIN_DIR)/single_wire_prover

# Cloud CPU targets (writes logs into results/, closing deep signatures via factored_stage3)
cloud-p11: $(BIN_DIR)/base10_p8_p9_sweep $(BIN_DIR)/factored_stage3
	mkdir -p results
	./$(BIN_DIR)/base10_p8_p9_sweep --p1 11 --outer-arena 300000 --center-arena 1000000 | tee results/base10_p11.log
	grep '\[OPEN SIG\]' results/base10_p11.log > results/base10_p11_open.txt || true
	@if [ -s results/base10_p11_open.txt ]; then ./$(BIN_DIR)/factored_stage3 --sig-file results/base10_p11_open.txt --base 10 | tee results/base10_p11_factored.log; fi

cloud-p12: $(BIN_DIR)/base10_p8_p9_sweep $(BIN_DIR)/factored_stage3
	mkdir -p results
	./$(BIN_DIR)/base10_p8_p9_sweep --p1 12 --outer-arena 300000 --center-arena 1000000 | tee results/base10_p12.log
	grep '\[OPEN SIG\]' results/base10_p12.log > results/base10_p12_open.txt || true
	@if [ -s results/base10_p12_open.txt ]; then ./$(BIN_DIR)/factored_stage3 --sig-file results/base10_p12_open.txt --base 10 | tee results/base10_p12_factored.log; fi

cloud-bases: $(BIN_DIR)/p2_family_sweep
	mkdir -p results
	./$(BIN_DIR)/p2_family_sweep --min-base 2 --max-base 50000 --outer-depth 2500 --center-depth 1500 --outer-arena 2500000 --center-arena 2500000 --print-certs | tee results/p2_bases_50000.log

package:
	mkdir -p $(DIST_DIR)
	COPYFILE_DISABLE=1 tar -czf $(DIST_DIR)/lychrel-automata-package.tar.gz \
		--exclude='bin' \
		--exclude='dist' \
		--exclude='results' \
		--exclude='__pycache__' \
		--exclude='.DS_Store' \
		README.md Makefile verify_certificates.py verify_theorems.py paper scripts src data

clean:
	rm -rf $(BIN_DIR) __pycache__
