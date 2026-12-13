# Algebraic Independence of π, log 2, and Catalan's Constant (Lean 4)

> [!NOTE]
> **Archived (v1 Milestone) — Superseded by [`0xOsprey/catalan-gieseking-independence`](https://github.com/0xOsprey/catalan-gieseking-independence).**
> All five Lean 4 modules in `lean/Catalan/` (`5,186` lines) are included verbatim in [`0xOsprey/catalan-gieseking-independence`](https://github.com/0xOsprey/catalan-gieseking-independence), which extends this result to joint algebraic independence of $`\pi`$, $`\log 2`$, Catalan's constant $`G`$, Gieseking's constant $`\mathrm{Cl}_2(\pi/3)`$ (the figure-eight knot complement volume), and **all** weight $`\ge 3`$ Hoffman–Lyndon multiple zeta values and odd zeta values $`\zeta(3), \zeta(5), \zeta(7), \dots`$ over $`\overline{\mathbb{Q}}`$.

A machine-verified Lean 4 proof that **π, log 2, and Catalan's constant** $`G`$ **are algebraically independent over** $`\overline{\mathbb{Q}}`$ — and in particular that **Catalan's constant is transcendental over** $`\mathbb{Q}`$.

Built on top of OpenAI's December 12, 2026 [`openai/math`](https://github.com/openai/math) library (commit [`0a7d702`](https://github.com/openai/math/tree/0a7d702)).

---

## Verified Main Theorems

In [`lean/Catalan/Main.lean`](lean/Catalan/Main.lean), under the namespace `OAI.NumberTheory.Transcendence.Catalan`:

```lean
theorem algebraicIndependent_pi_log2_catalan :
    AlgebraicIndependent (algebraicClosure ℚ ℂ)
      ![(Real.pi : ℂ), (Real.log 2 : ℂ), (catalanConstant : ℂ)]

theorem algebraicIndependent_pi_catalan :
    AlgebraicIndependent (algebraicClosure ℚ ℂ)
      ![(Real.pi : ℂ), (catalanConstant : ℂ)]

theorem catalanConstant_transcendental :
    Transcendental ℚ catalanConstant
```

where [`lean/Catalan/Integrals.lean`](lean/Catalan/Integrals.lean) defines Catalan's constant directly via its standard infinite series:

```lean
def catalanConstant : ℝ :=
  ∑' n : ℕ, (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) ^ 2
```

All three theorems compile cleanly (`EXIT_CODE=0`, **0 `sorry`s**, **5,186 lines** across 5 Lean 4 modules) and `#print axioms` confirms each depends strictly on Lean's three standard axioms:

```text
'OAI.NumberTheory.Transcendence.Catalan.algebraicIndependent_pi_log2_catalan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OAI.NumberTheory.Transcendence.Catalan.algebraicIndependent_pi_catalan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OAI.NumberTheory.Transcendence.Catalan.catalanConstant_transcendental' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

---

## Proof Overview & Attribution

### What is imported from `openai/math` (`0a7d702`)
- The Galois-orbit-stability engine: `LoopD.DQual.assembled`, `CoverReadyQual.assembled`, and `ProGalois.assembled` on $`\mathbb{P}^1_K \setminus \{0,1,\infty\}`$.
- Algebraic independence of $`\pi`$ and prime logarithms over $`\overline{\mathbb{Q}}`$: `MixedTate.algebraicIndependent_pi_primeLogs`.

### What is newly constructed here
OpenAI's Family 382 uses loops based at $`1/2`$ at the prime $`p = 2`$, which cannot reach Catalan's constant directly (weight-2 central commutators cancel on a loop, and $`p = 2`$ incurs 2-adic ramification at $`-1`$ and $`i`$). We resolve both obstructions by:

1. **Integrating along an open path** $`-1 \to i`$ on $`\mathbb{P}^1_{K_0} \setminus \{0, 1, \infty\}`$ over $`K_0 = \mathbb{Q}(i, \zeta_3)`$ (`dense_K0`), recovering $`\pi`$, $`\log 2`$, and $`G`$ explicitly in weight $`\le 2`$ comparison periods (`Integrals.lean`).
2. **Switching to the odd prime** $`p = 3`$, where $`-1 = (-1)^{3^n}`$ and $`i = (-i)^{3^n}`$ in $`K_0`$ kill the first Kummer cocycle identically.
3. **Constructing an explicit degree-27 Heisenberg** ($`\mathrm{UT}_3(\mathbb{F}_3)`$) **cover** $`u^3 = t`$, $`v^3 = 1 - t`$, $`w^3 = \alpha(u) := (1 - \zeta_3 u)/(1 - \zeta_3^2 u)`$ whose fiber over $`-1`$ trivializes cyclotomically while its fiber $`\alpha(i) = -(2 - \sqrt{3})\zeta_3`$ at $`i`$ is proven non-cubic in $`K_0(\mu_{3^\infty}, 2^{1/3^\infty}, (1-i)^{1/3^\infty})`$ via a **3-group Frattini reduction** and **arithmetic modulo 109** (`18` is not a cube mod `109`, while `ζ₃`, `2`, and `1 - i` are cubes) (`Mod109.lean`, `Kummer.lean`, `HeisenbergCover.lean`).
4. **Eliminating** $`G`$ **via `LoopD.DQual.assembled`**, obtaining infinitely many shifted roots $`G + k\lambda`$ ($`\lambda = -4i\,e_3(c_{\mathrm{cocycle}})\,\pi^2 \neq 0`$) for any purported polynomial relation over $`K_0`$, then discharging the remaining $`K_0[\pi, \log 2]`$ relation via `MixedTate.algebraicIndependent_pi_primeLogs` (`Main.lean`).

---

## Repository Contents

| Path | Lines | Purpose |
| :--- | ---: | :--- |
| [`lean/Catalan/Mod109.lean`](lean/Catalan/Mod109.lean) | 144 | Base field $`K_0 = \mathbb{Q}(i, \zeta_3)`$, `dense_K0`, mod 109 cubic checks |
| [`lean/Catalan/Integrals.lean`](lean/Catalan/Integrals.lean) | 712 | Definition of `catalanConstant`, path $`\gamma\colon -1 \to i`$, weight $`\le 2`$ integrals |
| [`lean/Catalan/Kummer.lean`](lean/Catalan/Kummer.lean) | 1,538 | 3-group Frattini reduction and Kummer construction of `exists_catalan_gal` |
| [`lean/Catalan/HeisenbergCover.lean`](lean/Catalan/HeisenbergCover.lean) | 2,275 | Explicit degree-27 $`\mathrm{UT}_3(\mathbb{F}_3)`$ cover and weight-2 `proBetti` cocycle |
| [`lean/Catalan/Main.lean`](lean/Catalan/Main.lean) | 517 | `LoopD.DQual` orbit transport + elimination proving all 3 theorems |
| [`paper/catalan_transcendence.tex`](paper/catalan_transcendence.tex) | 645 | Full LaTeX mathematical paper |
| [`paper/catalan_transcendence.md`](paper/catalan_transcendence.md) | 61 | Concise research note summary |
| [`verify/verify_catalan_proof.py`](verify/verify_catalan_proof.py) | 432 | Standalone stdlib Python symbolic, mod 109, quadrature, & 7×7 Galois checks |

---

## Reproducing the Lean 4 Verification

1. Clone `openai/math` at commit `0a7d702` and copy `lean/Catalan` into `OAI/NumberTheory/Transcendence/Catalan`:

```bash
git clone https://github.com/openai/math.git
cd math
git checkout 0a7d702
cp -r /path/to/catalan-transcendence/lean/Catalan lean/OAI/NumberTheory/Transcendence/Catalan
```

2. Build the target module (Lean `v4.34.1`, requires ~16–32 GB RAM for Mathlib/`openai/math` `.olean` cache or prebuilt cache):

```bash
cd lean
lake build OAI.NumberTheory.Transcendence.Catalan.Main
```

3. Verify standard axioms only:

```bash
lake env lean --stdin <<'EOF'
import OAI.NumberTheory.Transcendence.Catalan.Main
#print axioms OAI.NumberTheory.Transcendence.Catalan.algebraicIndependent_pi_log2_catalan
#print axioms OAI.NumberTheory.Transcendence.Catalan.algebraicIndependent_pi_catalan
#print axioms OAI.NumberTheory.Transcendence.Catalan.catalanConstant_transcendental
EOF
```

4. Optionally run the standalone Python cross-check script:

```bash
python3 verify/verify_catalan_proof.py
```
