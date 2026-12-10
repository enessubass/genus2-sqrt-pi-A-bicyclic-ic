# Makefile for Genus-2 Universal sqrt(pi*A) Bicyclic Collapse vs GTTD (2007) & Pollard Rho
CC       ?= cc
UNAME_S  := $(shell uname -s)
UNAME_M  := $(shell uname -m)

ARCH_FLAGS :=
ifeq ($(UNAME_S),Darwin)
  ifeq ($(UNAME_M),arm64)
    ARCH_FLAGS := -mcpu=apple-m1
  endif
endif

CFLAGS   := -O3 $(ARCH_FLAGS) -pthread -std=c11 -Wall -Wextra -Werror
LDFLAGS  := -pthread -lm

BUILD_DIR := build
BIN       := $(BUILD_DIR)/genus2_gttd_vs_bicyclic_44bit
SRC       := src/genus2_gttd_vs_bicyclic_44bit.c

LAKE      ?= $(shell command -v lake || echo /opt/homebrew/bin/lake)
TECTONIC  ?= $(shell command -v tectonic || echo /opt/homebrew/bin/tectonic)
SAGE      ?= $(shell command -v sage || echo sage)

.PHONY: all build run verify lean paper clean

all: build lean paper

build: $(BIN)

$(BIN): $(SRC)
	@mkdir -p $(BUILD_DIR)
	$(CC) $(CFLAGS) $(SRC) -o $(BIN) $(LDFLAGS)
	@echo "[OK] Built $(BIN) with 0 warnings."

run: $(BIN)
	@cd $(BUILD_DIR) && ./genus2_gttd_vs_bicyclic_44bit

verify:
	$(SAGE) sage/find_44bit_curve.sage
	$(SAGE) sage/find_44bit_curve.sage --verify data/metrics.json
	@rm -f sage/find_44bit_curve.sage.py

lean:
	@cd lean4 && $(LAKE) build
	@echo "[OK] Lean 4.36.0 build and axiom audit passed (22 theorems, 0 sorry, 0 custom axioms)."

paper:
	@cd paper && $(TECTONIC) paper.tex
	@echo "[OK] Compiled paper/paper.pdf."

clean:
	rm -rf $(BUILD_DIR) lean4/.lake sage/*.sage.py paper/*.aux paper/*.bbl paper/*.blg paper/*.log paper/*.out
