module

public import Mathlib
public import OAI.NumberTheory.Transcendence.Shared.DenseNF

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Catalan

open Complex IntermediateField Polynomial

/-- Primitive cube root of unity $\zeta_3 = e^{2\pi i / 3}$. -/
def zeta3 : ℂ := (-1 + Real.sqrt 3 * I) / 2

theorem zeta3_sq_add : zeta3 ^ 2 + zeta3 + 1 = 0 := by
  unfold zeta3
  have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h2 : ((-1 + (Real.sqrt 3 : ℂ) * I) / 2) ^ 2 + ((-1 + (Real.sqrt 3 : ℂ) * I) / 2) + 1 =
      (1 / 4 : ℂ) * ((Real.sqrt 3 : ℂ) ^ 2 * I ^ 2 + 3) := by ring
  rw [h2, I_sq, mul_neg_one, ← h3]
  ring

theorem zeta3_cubed : zeta3 ^ 3 = 1 := by
  linear_combination (zeta3 - 1) * zeta3_sq_add

theorem zeta3_ne_one : zeta3 ≠ 1 := by
  intro h
  have him := congrArg Complex.im h
  simp [zeta3] at him

/-- Base field $K_0 = \mathbb{Q}(i, \zeta_3) = \mathbb{Q}(\zeta_{12}) \subset \mathbb{C}$. -/
def K0 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({I, zeta3} : Set ℂ)

theorem I_mem_K0 : I ∈ K0 :=
  subset_adjoin ℚ ({I, zeta3} : Set ℂ) (by simp)

theorem zeta3_mem_K0 : zeta3 ∈ K0 :=
  subset_adjoin ℚ ({I, zeta3} : Set ℂ) (by simp)

theorem isIntegral_I : IsIntegral ℚ I :=
  IsIntegral.of_pow (n := 2) (by decide) (by rw [I_sq]; exact isIntegral_one.neg)

theorem isIntegral_zeta3 : IsIntegral ℚ zeta3 := by
  refine ⟨X ^ 2 + X + 1, ?_, ?_⟩
  · monicity!
  · simpa [eval₂_add, eval₂_pow, eval₂_X, eval₂_one] using zeta3_sq_add

instance : NumberField K0 := by
  have hfin : FiniteDimensional ℚ K0 :=
    IntermediateField.finiteDimensional_adjoin fun x hx => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact isIntegral_I
      · exact isIntegral_zeta3
  exact NumberField.of_module_finite ℚ K0

theorem dense_K0 : Dense (K0 : Set ℂ) :=
  dense_of_I_mem I_mem_K0

/-- Fiber parameter at $y = i$ (taking $u = -i$): $\alpha(i) = \frac{1 + i\zeta_3}{1 + i\zeta_3^2}$. -/
def alphaI : ℂ := (1 + I * zeta3) / (1 + I * zeta3 ^ 2)

theorem one_add_I_zeta3_sq_ne_zero : 1 + I * zeta3 ^ 2 ≠ 0 := by
  intro h
  have h1 : (1 + I * zeta3 ^ 2) * (1 - I * zeta3 ^ 2) = 1 - I ^ 2 * zeta3 ^ 4 := by ring
  rw [h, zero_mul, I_sq] at h1
  have h2 : zeta3 ^ 4 = zeta3 := by linear_combination zeta3 * zeta3_cubed
  rw [h2] at h1
  have h3 : zeta3 = -1 := by linear_combination -h1
  have h4 := zeta3_sq_add
  rw [h3] at h4
  norm_num at h4

theorem alphaI_mem_K0 : alphaI ∈ K0 := by
  unfold alphaI
  exact K0.div_mem (K0.add_mem K0.one_mem (K0.mul_mem I_mem_K0 zeta3_mem_K0))
    (K0.add_mem K0.one_mem (K0.mul_mem I_mem_K0 (K0.pow_mem zeta3_mem_K0 2)))

theorem alphaI_eq_unit : alphaI = -(2 + I * (zeta3 - zeta3 ^ 2)) * zeta3 := by
  have hd := one_add_I_zeta3_sq_ne_zero
  unfold alphaI
  rw [div_eq_iff hd]
  have hz2 : zeta3 ^ 2 = -zeta3 - 1 := by linear_combination zeta3_sq_add
  have hz3 : zeta3 ^ 3 = 1 := zeta3_cubed
  have hz4 : zeta3 ^ 4 = zeta3 := by linear_combination zeta3 * hz3
  have h1 : -(2 + I * (zeta3 - zeta3 ^ 2)) * zeta3 * (1 + I * zeta3 ^ 2) =
      -2 * zeta3 - 2 * I * zeta3 ^ 3 - I * zeta3 ^ 2 + I * zeta3 ^ 3
      - I ^ 2 * zeta3 ^ 4 + I ^ 2 * zeta3 ^ 5 := by ring
  have hz5 : zeta3 ^ 5 = zeta3 ^ 2 := by linear_combination zeta3 ^ 2 * hz3
  rw [h1, I_sq, hz3, hz4, hz5, hz2]
  ring

theorem alphaI_ne_zero : alphaI ≠ 0 := by
  unfold alphaI
  refine div_ne_zero ?_ one_add_I_zeta3_sq_ne_zero
  intro h
  have h1 : (1 + I * zeta3) * (1 - I * zeta3) = 1 - I ^ 2 * zeta3 ^ 2 := by ring
  rw [h, zero_mul, I_sq] at h1
  have h2 : zeta3 = 0 := by linear_combination h1 + zeta3_sq_add
  have h3 := zeta3_cubed
  rw [h2] at h3
  norm_num at h3

theorem alpha_minus1_eq : (1 - zeta3 * (-1)) / (1 - zeta3 ^ 2 * (-1)) = zeta3 := by
  have hd : 1 - zeta3 ^ 2 * (-1) ≠ 0 := by
    intro h
    have h1 : zeta3 = 0 := by linear_combination -h + zeta3_sq_add
    have h2 := zeta3_cubed
    rw [h1] at h2
    norm_num at h2
  rw [div_eq_iff hd]
  linear_combination -zeta3_cubed

/-- Mod-109 arithmetic witness: $\zeta_3$, $2$, and $1-i$ are cubes in $\mathbb{F}_{109}^\times$,
while $\alpha(i) \equiv 18$ is not. -/
theorem mod109_noncube :
    (76 : ZMod 109) ^ 2 + 1 = 0 ∧
    (63 : ZMod 109) ^ 2 + 63 + 1 = 0 ∧
    (63 : ZMod 109) ^ 36 = 1 ∧
    (2 : ZMod 109) ^ 36 = 1 ∧
    ((1 - 76 : ZMod 109)) ^ 36 = 1 ∧
    (1 + 76 * 63 ^ 2 : ZMod 109) ≠ 0 ∧
    (1 + 76 * 63 : ZMod 109) = 18 * (1 + 76 * 63 ^ 2) ∧
    (18 : ZMod 109) ^ 36 ≠ 1 := by
  decide


theorem two_eq_I_mul_one_sub_I_sq : (2 : ℂ) = I * (1 - I) ^ 2 := by
  have h : I * (1 - I) ^ 2 = I - 2 * I ^ 2 + I ^ 3 := by ring
  rw [h, show I ^ 3 = I * I ^ 2 by ring, I_sq]
  ring

/-- Mod-37 arithmetic witness: $\zeta_3$ is a cube in $\mathbb{F}_{37}^\times$,
while $1 - i \equiv 7$ is not. -/
theorem mod37_noncube :
    (31 : ZMod 37) ^ 2 + 1 = 0 ∧
    (26 : ZMod 37) ^ 2 + 26 + 1 = 0 ∧
    (26 : ZMod 37) ^ 12 = 1 ∧
    (1 - 31 : ZMod 37) ^ 12 ≠ 1 := by
  decide

end OAI.NumberTheory.Transcendence.Catalan
