# Genus-2 $\sqrt{\pi A}$ Automorphism Advantage: Zero-Linear-Algebra Bicyclic Collapse vs. GTTD (2007) & Pollard Rho

[![C11 Build](https://img.shields.io/badge/C11-Zero%20Warnings-brightgreen.svg)](#quick-start)
[![Lean 4.36.0](https://img.shields.io/badge/Lean%204.36.0-22%20%2B%2024%20Theorems%20%7C%200%20sorry-blue.svg)](#formal-verification-lean-4360)
[![SageMath 10.9](https://img.shields.io/badge/SageMath%2010.9-100%25%20Verified-blueviolet.svg)](#independent-sagemath-verification)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

> **Accompanying paper:** *"The $\sqrt{\pi A}$ Automorphism Advantage in Genus-2 Index Calculus: Zero-Linear-Algebra Bicyclic Collapse, Inert $\mu_6$ Jacobians, and an 8-Core 46-Bit Wall-Clock Victory over GTTD and Pollard Rho"* ([`paper/paper.pdf`](paper/paper.pdf))

---

## Highlights

1. **Universal $\sqrt{\pi A}$ Step-Ratio Theorem:** On a genus-$2$ hyperelliptic Jacobian ($\#\operatorname{Jac}(C)(\mathbb{F}_p) = r \approx p^2$) with automorphism group $|\operatorname{Aut}(C)| = 2A$, pure-weight-$2$ zero-small-base ($|\mathcal{F}_{\mathrm{small}}| = 0$) **Bicyclic Collapse** accelerates linearly by $A$ ($\mathbb{E}[\text{Steps}_{\text{Bicyclic}}] \approx \frac{p}{2A}$), whereas automorphism-accelerated Pollard rho improves only by $\sqrt{A}$ ($\mathbb{E}[\text{Steps}_{\text{Rho}}] \approx \frac{\sqrt{\pi}}{2\sqrt{A}}\,p$), yielding a permanent asymptotic step ratio of **$\sqrt{\pi A}$** ($1.772\times$ for $A=1$, $3.070\times$ for $A=3$, $3.963\times$ for $A=5$). Verified across **178/178** blind SHA-256 DLPs (`1.955×`, `2.787×`, `4.098×–4.488×`).
2. **Inert Even-Degree $j=0$-Cousin $\mu_6$ Family ($y^2 = c x^6 + a x^3 + b$, $c$ non-square):** Eliminates the mandatory $\mathbb{F}_p$-rational $3$-torsion class $[\infty_+ - \infty_-]$ of the monic model ($c=1$), producing strictly prime-order ($h=1$) simple Jacobians and guaranteeing $\deg(f - v^2) = 6$ ($c - s_1^2 \neq 0$) for branch-free, single-inversion closed-form Cantor arithmetic.
3. **Live 3-Way C11 Victory over GTTD (2007) and Pollard Rho (`34/34` consensus `k_GTTD == k_Bicyclic == k_Rho`):** Using identical $B=64$ Montgomery batch-inversion Cantor arithmetic and Barrett $\mathbb{F}_p$ multiplication, Bicyclic Collapse ($|\mathcal{F}_{\mathrm{small}}| = 0$, **$0.000\text{ ms}$ linear algebra**) beats:
   - **GTTD ($S = 2\sqrt{V}$ + sparse Wiedemann mod $r$):** **`1.33×–1.38×`** faster wall-clock (`1.20×–1.31×` fewer steps),
   - **GTTD ($S = V^{2/3}$ + sparse Wiedemann mod $r$):** **`1.43×–3.64×`** faster wall-clock,
   - **Batch-64 $\mu_{10}$-Pollard Rho:** **`1.54×–2.50×`** faster wall-clock.
4. **Five-Layer Parallel Buffered DSU & 8-Core 46-Bit Record:**
   - Zero-precomputation lazy orbits (`90×` faster init), `B=64` Montgomery batch inversion, zero-`fr_inv` $\mu_{10}$ group-closure tree merging, cache-aligned 32-byte `UnifiedDsuSlot`, and lock-free `find` + per-root deadlock-free buffered batch-edge union (`256`-edge buffers + `16`-ahead prefetch).
   - **`42`-bit (8 cores):** **`3.32 ms`** vs. `8.08 ms` Rho (**`2.44×`**, `6.34×` faster than prior single-lock DSU).
   - **`44`-bit (8 cores):** **`7.39 ms`** interleaved (`7.60 ms` main) vs. `14.35 ms` / `13.68 ms` Rho (**`1.80×–1.94×`**), with **`5.71×`** $1\text{c}\to 8\text{c}$ solve scaling (`71.4%` core efficiency).
   - **`46`-bit Record (8 cores, $p = 6\,200\,071$, $r = 38\,499\,313\,390\,141$):** **`12.55 ms`** (`12.23 ms` solve) vs. `26.27 ms` Rho = **`2.09×` wall-clock victory** (`2.15×` solve-only).
5. **Machine-Checked Lean 4.36.0 Formal Proofs:** **22 public theorems** in [`lean4/GttdVsBicyclic44.lean`](lean4/GttdVsBicyclic44.lean) (+ **24** in companion `Genus2SqrtPiA.lean` = **46 total**), standalone Mathlib-free, **`0 sorry`**, **`0` custom axioms**.

---

## Key Benchmark Results

### 1. Live 3-Way Race (`T = 1`, `B = 64` Batch Inversion across All Solvers)

| Bits | $p$ | $V \approx p/10$ | Verified | GTTD $S=2\sqrt{V}$ (Total / Wied) | GTTD $S=V^{2/3}$ (Total / Wied) | **Bicyclic (`\|F\|=0`)** | Batch-64 Rho | Speedup (vs $V^{1/2}$ / $V^{2/3}$ / Rho) |
|---:|---:|---:|:---:|:---:|:---:|:---:|:---:|:---:|
| 26b | `5,851` | `585` | 10/10 | `0.250 ms` (`0.063`) | `0.259 ms` (`0.073`) | **`0.181 ms`** (`0.000` linalg) | `0.278 ms` | **`1.38×`** / **`1.43×`** / **`1.54×`** |
| 30b | `23,291` | `2,329` | 10/10 | `0.515 ms` (`0.088`) | `0.878 ms` (`0.447`) | **`0.381 ms`** (`0.000` linalg) | `0.844 ms` | **`1.35×`** / **`2.30×`** / **`2.22×`** |
| 34b | `92,791` | `9,279` | 8/8 | `1.501 ms` (`0.187`) | `3.698 ms` (`2.316`) | **`1.088 ms`** (`0.000` linalg) | `2.722 ms` | **`1.38×`** / **`3.40×`** / **`2.50×`** |
| 38b | `371,191` | `37,119` | 6/6 | `5.470 ms` (`0.417`) | `14.959 ms` (`9.436`) | **`4.105 ms`** (`0.000` linalg) | `7.681 ms` | **`1.33×`** / **`3.64×`** / **`1.87×`** |

### 2. 8-Core (`T = 8`) Wall-Clock Records (`34b–46b`)

| Bits | $p$ | Prime Order $r$ | $V$ | Verified | Bicyclic IC (Solve / Total) | Batch-64 $\mu_{10}$-Rho | Step Ratio ($\sqrt{5\pi} \approx 3.963$) | Wall-Clock Victory (Total / Solve) |
|---:|---:|---:|---:|:---:|:---:|:---:|:---:|:---:|
| 34b | `92,791` | `8,690,243,411` | `9,279` | 10/10 | `0.54 ms` / **`0.55 ms`** | `1.92 ms` | `3.971×` | **`3.51×`** (`3.55×`) |
| 38b | `371,191` | `137,790,553,501` | `37,119` | 10/10 | `1.15 ms` / **`1.17 ms`** | `2.94 ms` | `3.696×` | **`2.51×`** (`2.57×`) |
| 42b | `1,483,151` | `2,200,092,259,361` | `148,315` | 10/10 | `3.23 ms` / **`3.32 ms`** | `8.08 ms` | `4.415×` | **`2.44×`** (`2.50×`) |
| **44b** | `3,500,771` | `12,264,922,680,011` | `350,077` | 12/12 | `7.43 ms` / **`7.60 ms`** | `13.68 ms` | `3.592×` | **`1.80×`** (`1.84×`; `1.94×` @ `7.39 ms` interleaved) |
| **46b** | **`6,200,071`** | **`38,499,313,390,141`** | **`620,007`** | **5/5** | **`12.23 ms` / `12.55 ms`** | **`26.27 ms`** | **`4.313×`** | **`2.09×` (`2.15×`)** |

### 3. Honest $O(p/A)$ Memory Wall

| Jacobian Bits | $p$ Bits | $A = 1$ ($\mu_2$) | $A = 3$ ($\mu_6$) | **$A = 5$ ($\mu_{10}$)** | Practicality |
|---:|---:|---:|---:|---:|:---|
| **64-bit** | 32-bit | 56.0 GB | 18.7 GB | **11.2 GB** | Practical on a single server (`~2.5–3×` over Rho) |
| 80-bit | 40-bit | 20.0 TB | 6.67 TB | **4.00 TB** | High-memory node / cluster boundary |
| 96-bit | 48-bit | 6.00 PB | 2.00 PB | **1.20 PB** | RAM wall |
| 128-bit | 64-bit | 448 EB | 149 EB | **89.6 EB** | Infeasible — $O(1)$-RAM Pollard rho remains essential |

---

## Repository Structure

```text
.
├── Makefile                                # Build C11 engine, run Lean 4 proofs, verify Sage, compile paper
├── LICENSE                                 # MIT License
├── README.md
├── .github/workflows/ci.yml                # GitHub Actions CI (GCC/Clang C11 + Lean 4.36.0 + JSON checks)
├── src/
│   └── genus2_gttd_vs_bicyclic_44bit.c     # Unified C11 engine: GTTD (Wiedemann) + ParDSU Bicyclic + Batch-64 Rho
├── sage/
│   └── find_44bit_curve.sage               # Independent SageMath 10.9 curve order + metrics.json verifier
├── lean4/
│   ├── lakefile.toml                       # Standalone Lean 4.36.0 package (zero Mathlib dependencies)
│   ├── lean-toolchain                      # leanprover/lean4:v4.36.0
│   ├── GttdVsBicyclic44.lean               # 22 machine-checked theorems (Batch-Inv, mu_{2A}, GTTD, ParDSU)
│   └── AuditAxioms.lean                    # `#print axioms` audit for all 22 public theorems
├── data/
│   ├── metrics.json                        # Full 3-way, 8-core 34b–46b record, and 1c->8c scaling measurements
│   └── metrics_three_families.json         # Full 178/178 3-family (A=1,3,5) + inert mu_6 + RAM wall dataset
└── paper/
    ├── paper.tex                           # Camera-ready LaTeX source
    ├── references.bib                      # Complete bibliography
    └── paper.pdf                           # Compiled paper (0 errors, 0 undefined citations)
```

---

## Quick Start

### Build & Run the C11 Benchmark Engine
```bash
make build
make run
```
Compiles `src/genus2_gttd_vs_bicyclic_44bit.c` with `-O3 -pthread -std=c11 -Wall -Wextra -Werror` (plus `-mcpu=apple-m1` on Apple Silicon).

### Formal Verification (Lean 4.36.0)
```bash
make lean
```
Builds `lean4/GttdVsBicyclic44.lean` and executes `lean4/AuditAxioms.lean`, printing axioms for all **22** public theorems and confirming `0 sorry`, `0 admit`, `0 native_decide`, and `0` custom axioms.

### Independent SageMath Verification
```bash
make verify
```
Independently proves Hasse--Weil prime group order uniqueness ($r \cdot G = 0$, $\sigma(G) = \mu_5 G$) for all $7/7$ curves (`26b–46b`) and verifies every SHA-256 DLP solution (`k_GTTD == k_Bicyclic == k_Rho`) recorded in `data/metrics.json`.

### Compile the Academic Paper
```bash
make paper
```
Compiles `paper/paper.tex` into `paper/paper.pdf` via `tectonic`.

---

## Citation

```bibtex
@misc{subas2026genus2sqrtpiA,
  author       = {Enes Subas},
  title        = {The $\sqrt{\pi A}$ Automorphism Advantage in Genus-2 Index Calculus:
                  Zero-Linear-Algebra Bicyclic Collapse, Inert $\mu_6$ Jacobians,
                  and an 8-Core 46-Bit Wall-Clock Victory over {GTTD} and {Pollard} Rho},
  year         = {2026},
  howpublished = {\url{https://github.com/enessubass/genus2-sqrt-pi-A-bicyclic-ic}}
}
```
