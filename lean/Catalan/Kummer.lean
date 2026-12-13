module

public import OAI.NumberTheory.Transcendence.Catalan.Mod109
public import OAI.NumberTheory.Transcendence.Fields.TopAuto
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Catalan

open Complex IntermediateField Polynomial

/-! ## Elementary cyclic cubic Kummer descent -/

private lemma mem_adjoin_simple_of_mem {K : IntermediateField ℚ ℂ} {a x : ℂ} (hx : x ∈ K) :
    x ∈ K⟮a⟯ :=
  IntermediateField.algebraMap_mem K⟮a⟯ ⟨x, hx⟩

private lemma irreducible_of_deg_le_three {F : Type*} [Field F] {p : F[X]}
    (hpos : 1 ≤ p.natDegree) (hle : p.natDegree ≤ 3) (hno : ∀ x : F, ¬p.IsRoot x) :
    Irreducible p := by
  have hp0 : p ≠ 0 := by intro h; rw [h, natDegree_zero] at hpos; omega
  refine ⟨fun h => ?_, fun {q r} hpqr => ?_⟩
  · obtain ⟨c, _, rfl⟩ := Polynomial.isUnit_iff.mp h
    simp at hpos
  · have hq0 : q ≠ 0 := fun h => by rw [h, zero_mul] at hpqr; exact hp0 hpqr
    have hr0 : r ≠ 0 := fun h => by rw [h, mul_zero] at hpqr; exact hp0 hpqr
    have hdeg : q.natDegree + r.natDegree = p.natDegree := by rw [hpqr, natDegree_mul hq0 hr0]
    by_cases hqd : q.natDegree = 0
    · left; rw [Polynomial.eq_C_of_natDegree_eq_zero hqd]
      exact isUnit_C.mpr (Ne.isUnit fun hc => hq0 (by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hqd, hc, map_zero]))
    · by_cases hrd : r.natDegree = 0
      · right; rw [Polynomial.eq_C_of_natDegree_eq_zero hrd]
        exact isUnit_C.mpr (Ne.isUnit fun hc => hr0 (by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hrd, hc, map_zero]))
      · exfalso
        have hlin : ∀ f : F[X], f.natDegree = 1 → ∃ x : F, f.IsRoot x := by
          intro f hf1
          have hf0 : f ≠ 0 := fun h => by rw [h, natDegree_zero] at hf1; omega
          have hlc : f.coeff 1 ≠ 0 := by
            have := Polynomial.leadingCoeff_ne_zero.mpr hf0
            rwa [Polynomial.leadingCoeff, hf1] at this
          have hlin_eq : f = C (f.coeff 1) * X + C (f.coeff 0) := by
            ext n
            rw [coeff_add, coeff_C_mul, coeff_X, coeff_C]
            rcases n with _ | _ | k
            · simp
            · simp
            · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
          refine ⟨-f.coeff 0 / f.coeff 1, ?_⟩
          rw [IsRoot.def]
          calc eval (-f.coeff 0 / f.coeff 1) f
              = eval (-f.coeff 0 / f.coeff 1) (C (f.coeff 1) * X + C (f.coeff 0)) :=
                congrArg (eval _) hlin_eq
            _ = 0 := by simp only [eval_add, eval_mul, eval_C, eval_X]; field_simp [hlc]; ring
        have h1 : q.natDegree = 1 ∨ r.natDegree = 1 := by omega
        rcases h1 with hq1 | hr1
        · obtain ⟨x, hx⟩ := hlin q hq1
          exact hno x (by rw [IsRoot.def, hpqr, eval_mul, hx, zero_mul])
        · obtain ⟨x, hx⟩ := hlin r hr1
          exact hno x (by rw [IsRoot.def, hpqr, eval_mul, hx, mul_zero])

theorem irreducible_X_pow_three_sub {F : Type*} [Field F] {a : F}
    (hno : ∀ c : F, c ^ 3 ≠ a) : Irreducible (X ^ 3 - C a : F[X]) := by
  have hdeg : (X ^ 3 - C a : F[X]).natDegree = 3 := by compute_degree!
  refine irreducible_of_deg_le_three (by rw [hdeg]; decide) (by rw [hdeg]) ?_
  intro c hc
  rw [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hc
  exact hno c hc

theorem eq_zeta3_pow_of_pow_three_eq {x y : ℂ} (h : x ^ 3 = y ^ 3) :
    ∃ r : Fin 3, x = zeta3 ^ (r : ℕ) * y := by
  have hfac : (x - y) * (x - zeta3 * y) * (x - zeta3 ^ 2 * y) = 0 := by
    have hz1 : 1 + zeta3 + zeta3 ^ 2 = 0 := by linear_combination zeta3_sq_add
    have hz2 : zeta3 + zeta3 ^ 2 + zeta3 ^ 3 = 0 := by
      rw [zeta3_cubed]; linear_combination zeta3_sq_add
    calc (x - y) * (x - zeta3 * y) * (x - zeta3 ^ 2 * y)
        = x ^ 3 - y ^ 3 * zeta3 ^ 3
          - x ^ 2 * y * (1 + zeta3 + zeta3 ^ 2)
          + x * y ^ 2 * (zeta3 + zeta3 ^ 2 + zeta3 ^ 3) := by ring
      _ = 0 := by
        rw [h, zeta3_cubed, hz1]
        linear_combination (x * y ^ 2) * zeta3_sq_add
  rcases mul_eq_zero.mp hfac with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · exact ⟨0, by simp [sub_eq_zero.mp h1]⟩
    · exact ⟨1, by simp [sub_eq_zero.mp h2]⟩
  · exact ⟨2, by simp [sub_eq_zero.mp h3]⟩

theorem zeta3_pow_ne_of_ne {r s : ℕ} (hr : r < 3) (hs : s < 3) (hne : r ≠ s) :
    zeta3 ^ r ≠ zeta3 ^ s := by
  intro hcz
  rcases Nat.lt_trichotomy r s with hlt | heq | hgt
  · have hd : zeta3 ^ (s - r) = 1 → False := by
      intro h1
      have hsr : s - r = 1 ∨ s - r = 2 := by omega
      rcases hsr with hsr1 | hsr2
      · rw [hsr1, pow_one] at h1; exact zeta3_ne_one h1
      · rw [hsr2] at h1
        have hzq := zeta3_sq_add
        have hsum : zeta3 = -2 := by linear_combination hzq - h1
        rw [hsum] at h1; norm_num at h1
    have hk : zeta3 ^ r * (zeta3 ^ (s - r) - 1) = 0 := by
      rw [mul_sub, ← pow_add, Nat.add_sub_of_le hlt.le, mul_one, hcz, sub_self]
    rcases mul_eq_zero.mp hk with hr0 | hsr0
    · have hp : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases hp with rfl | rfl | rfl
      · simp at hr0
      · simp at hr0; have h3 := zeta3_cubed; rw [hr0] at h3; norm_num at h3
      · have h3 := zeta3_cubed; rw [show zeta3 ^ 3 = zeta3 ^ 2 * zeta3 by ring, hr0] at h3; norm_num at h3
    · exact hd (sub_eq_zero.mp hsr0)
  · exact hne heq
  · have hd : zeta3 ^ (r - s) = 1 → False := by
      intro h1
      have hrs : r - s = 1 ∨ r - s = 2 := by omega
      rcases hrs with hrs1 | hrs2
      · rw [hrs1, pow_one] at h1; exact zeta3_ne_one h1
      · rw [hrs2] at h1
        have hzq := zeta3_sq_add
        have hsum : zeta3 = -2 := by linear_combination hzq - h1
        rw [hsum] at h1; norm_num at h1
    have hk : zeta3 ^ s * (zeta3 ^ (r - s) - 1) = 0 := by
      rw [mul_sub, ← pow_add, Nat.add_sub_of_le hgt.le, mul_one, hcz, sub_self]
    rcases mul_eq_zero.mp hk with hs0 | hrs0
    · have hp : s = 0 ∨ s = 1 ∨ s = 2 := by omega
      rcases hp with rfl | rfl | rfl
      · simp at hs0
      · simp at hs0; have h3 := zeta3_cubed; rw [hs0] at h3; norm_num at h3
      · have h3 := zeta3_cubed; rw [show zeta3 ^ 3 = zeta3 ^ 2 * zeta3 by ring, hs0] at h3; norm_num at h3
    · exact hd (sub_eq_zero.mp hrs0)

private lemma cubic_step_aux (F : IntermediateField ℚ ℂ) (hζ : zeta3 ∈ F)
    {a : ℂ} (haF : a ∈ F) (hno : ∀ c ∈ F, c ^ 3 ≠ a)
    {α : ℂ} (hα : α ^ 3 = a) :
    ∃ τ : F⟮α⟯ →ₐ[F] F⟮α⟯,
      (τ ⟨α, IntermediateField.mem_adjoin_simple_self F α⟩ : ℂ) = zeta3 * α ∧
      (∀ z : F⟮α⟯, τ (τ (τ z)) = z) ∧
      (∀ z : F⟮α⟯, τ z = z → (z : ℂ) ∈ F) ∧
      (∀ {b : ℂ} (hbF : b ∈ F) {y : ℂ} (hyF : y ∈ F⟮α⟯), y ^ 3 = b →
        ∃ r : Fin 3, ∃ c ∈ F, b = c ^ 3 * a ^ (r : ℕ)) := by
  have hα_int : IsIntegral F α := by
    refine ⟨X ^ 3 - C ⟨a, haF⟩, monic_X_pow_sub_C _ (by decide), ?_⟩
    simp [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, hα]
  let fpoly : F[X] := X ^ 3 - C ⟨a, haF⟩
  have hf_irr : Irreducible fpoly := irreducible_X_pow_three_sub (fun ⟨c, hc⟩ he =>
    hno c hc (congrArg Subtype.val he))
  have hf_mon : fpoly.Monic := monic_X_pow_sub_C _ (by decide)
  have hf_aeval : aeval α fpoly = 0 := by simp [fpoly, hα]
  have hmin : minpoly F α = fpoly := (minpoly.eq_of_irreducible_of_monic hf_irr hf_aeval hf_mon).symm
  let pb := IntermediateField.adjoin.powerBasis hα_int
  have hdim : pb.dim = 3 := by
    rw [IntermediateField.adjoin.powerBasis_dim, hmin]
    dsimp [fpoly]; compute_degree!
  let ζF : F⟮α⟯ := algebraMap F F⟮α⟯ ⟨zeta3, hζ⟩
  have hα_mem : α ∈ F⟮α⟯ := IntermediateField.mem_adjoin_simple_self F α
  have hζα_aeval : aeval (ζF * pb.gen) (minpoly F (pb.gen : F⟮α⟯)) = 0 := by
    have hmin_pb : minpoly F (pb.gen : F⟮α⟯) = fpoly := by
      refine (minpoly.eq_of_irreducible_of_monic hf_irr (Subtype.ext ?_) hf_mon).symm
      simp only [fpoly, map_sub, map_pow, aeval_X, aeval_C, Subalgebra.coe_zero]
      change (pb.gen : ℂ) ^ 3 - a = 0
      rw [show (pb.gen : ℂ) = α from rfl, hα, sub_self]
    rw [hmin_pb]
    apply Subtype.ext
    simp only [fpoly, map_sub, map_pow, aeval_X, aeval_C]
    change (zeta3 * α) ^ 3 - a = 0
    rw [mul_pow, zeta3_cubed, one_mul, hα, sub_self]
  let τ : F⟮α⟯ →ₐ[F] F⟮α⟯ := pb.lift (ζF * pb.gen) hζα_aeval
  have hτ_gen : τ pb.gen = ζF * pb.gen := pb.lift_gen _ _
  have hτ_cube : ∀ z : F⟮α⟯, τ (τ (τ z)) = z := by
    have heq : τ.comp (τ.comp τ) = AlgHom.id F F⟮α⟯ := by
      apply pb.algHom_ext
      simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq]
      rw [hτ_gen, map_mul, hτ_gen, AlgHom.commutes, map_mul, map_mul, hτ_gen, AlgHom.commutes]
      ext
      change zeta3 * (zeta3 * (zeta3 * α)) = α
      linear_combination α * zeta3_cubed
    exact fun z => DFunLike.congr_fun heq z
  have hcoord_eq {y : F⟮α⟯} {r : Fin 3} (hr : (τ y : ℂ) = zeta3 ^ (r : ℕ) * (y : ℂ)) :
      ∀ i : Fin pb.dim, (i : ℕ) ≠ (r : ℕ) → pb.basis.repr y i = 0 := by
    let coords := pb.basis.repr y
    have hy_expand : y = ∑ i : Fin pb.dim, (coords i) • (pb.gen ^ (i : ℕ)) := by
      simpa [pb.basis_eq_pow] using (pb.basis.sum_repr y).symm
    have hτ_expand : τ y = ∑ i : Fin pb.dim, (coords i) • (ζF ^ (i : ℕ) * pb.gen ^ (i : ℕ)) := by
      calc τ y = τ (∑ i : Fin pb.dim, (coords i) • (pb.gen ^ (i : ℕ))) := congrArg τ hy_expand
        _ = ∑ i : Fin pb.dim, (coords i) • ((τ pb.gen) ^ (i : ℕ)) := by
            simp [map_sum, Algebra.smul_def, map_mul, map_pow]
        _ = ∑ i : Fin pb.dim, (coords i) • (ζF ^ (i : ℕ) * pb.gen ^ (i : ℕ)) := by
            simp [hτ_gen, mul_pow]
    have hdiff_zero : ∑ i : Fin pb.dim, ((⟨zeta3, hζ⟩ ^ (r : ℕ) - ⟨zeta3, hζ⟩ ^ (i : ℕ)) * coords i) • pb.basis i = 0 := by
      have hmul : algebraMap F F⟮α⟯ (⟨zeta3, hζ⟩ ^ (r : ℕ)) * y = τ y := by
        ext; simpa using hr.symm
      have hlhs : algebraMap F F⟮α⟯ (⟨zeta3, hζ⟩ ^ (r : ℕ)) * y =
          ∑ i : Fin pb.dim, (⟨zeta3, hζ⟩ ^ (r : ℕ) * coords i) • pb.basis i := by
        rw [hy_expand, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pb.basis_eq_pow, Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]
      have hrhs : τ y = ∑ i : Fin pb.dim, (⟨zeta3, hζ⟩ ^ (i : ℕ) * coords i) • pb.basis i := by
        rw [hτ_expand]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pb.basis_eq_pow, Algebra.smul_def, Algebra.smul_def, map_mul]
        change _ = algebraMap F F⟮α⟯ ⟨zeta3, hζ⟩ ^ (i : ℕ) * _ * _
        simp only [ζF]; ring
      have h0 : ∑ i : Fin pb.dim, (⟨zeta3, hζ⟩ ^ (r : ℕ) * coords i) • pb.basis i -
          ∑ i : Fin pb.dim, (⟨zeta3, hζ⟩ ^ (i : ℕ) * coords i) • pb.basis i = 0 := by
        rw [← hlhs, ← hrhs, hmul, sub_self]
      simpa [Finset.sum_sub_distrib, sub_smul, sub_mul] using h0
    have hlin := Fintype.linearIndependent_iff.mp pb.basis.linearIndependent _ hdiff_zero
    intro i hi
    have hci : ((⟨zeta3, hζ⟩ ^ (r : ℕ) - ⟨zeta3, hζ⟩ ^ (i : ℕ)) * coords i) = 0 := hlin i
    have hne : (⟨zeta3, hζ⟩ ^ (r : ℕ) - ⟨zeta3, hζ⟩ ^ (i : ℕ) : F) ≠ 0 := by
      intro hz
      have hcz : zeta3 ^ (r : ℕ) = zeta3 ^ (i : ℕ) := by
        have := congrArg Subtype.val hz
        simpa [sub_eq_zero] using this
      exact zeta3_pow_ne_of_ne r.2 (by omega) (Ne.symm hi) hcz
    exact (mul_eq_zero.mp hci).resolve_left hne
  have hfixed : ∀ z : F⟮α⟯, τ z = z → (z : ℂ) ∈ F := by
    intro z hz
    have hzr : (τ z : ℂ) = zeta3 ^ ((0 : Fin 3) : ℕ) * (z : ℂ) := by simp [hz]
    have hcz := hcoord_eq hzr
    let r0 : Fin pb.dim := ⟨0, by omega⟩
    have hr0 : pb.basis r0 = 1 := by rw [pb.basis_eq_pow]; simp [r0]
    have hz_expand : z = (pb.basis.repr z r0) • (1 : F⟮α⟯) := by
      have hs := (pb.basis.sum_repr z).symm
      conv_lhs => rw [hs]
      rw [Finset.sum_eq_single r0]
      · rw [hr0]
      · intro i _ hne
        have hine : (i : ℕ) ≠ ((0 : Fin 3) : ℕ) := fun h => hne (Fin.ext h)
        simp [hcz i hine]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    have hcoe : (z : ℂ) = (pb.basis.repr z r0 : ℂ) := by
      have := congrArg Subtype.val hz_expand
      simpa [Algebra.smul_def] using this
    rw [hcoe]
    exact (pb.basis.repr z r0).2
  refine ⟨τ, ?_, hτ_cube, hfixed, ?_⟩
  · have : (pb.gen : F⟮α⟯) = ⟨α, hα_mem⟩ := rfl
    rw [← this, hτ_gen]; rfl
  · intro b hbF y hyF hy
    let ysub : F⟮α⟯ := ⟨y, hyF⟩
    have hτy_pow : (τ ysub : ℂ) ^ 3 = (ysub : ℂ) ^ 3 := by
      have h1 : (τ ysub) ^ 3 = τ (ysub ^ 3) := (map_pow τ ysub 3).symm
      have h2 : ysub ^ 3 = algebraMap F F⟮α⟯ ⟨b, hbF⟩ := Subtype.ext hy
      rw [← Subalgebra.coe_pow, ← map_pow, h2, AlgHom.commutes]
      simp [ysub, hy]
    obtain ⟨r, hr⟩ := eq_zeta3_pow_of_pow_three_eq hτy_pow
    have hcz := hcoord_eq hr
    let rdim : Fin pb.dim := ⟨r, by omega⟩
    have hrdim : pb.basis rdim = pb.gen ^ (r : ℕ) := by
      rw [pb.basis_eq_pow]
    have hy_expand : ysub = (pb.basis.repr ysub rdim) • (pb.gen ^ (r : ℕ)) := by
      have hs := (pb.basis.sum_repr ysub).symm
      conv_lhs => rw [hs]
      rw [Finset.sum_eq_single rdim]
      · rw [hrdim]
      · intro i _ hne
        have hine : (i : ℕ) ≠ (r : ℕ) := fun h => hne (Fin.ext h)
        simp [hcz i hine]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    refine ⟨r, (pb.basis.repr ysub rdim : ℂ), (pb.basis.repr ysub rdim).2, ?_⟩
    have hcoe : y = (pb.basis.repr ysub rdim : ℂ) * α ^ (r : ℕ) := by
      have := congrArg Subtype.val hy_expand
      change y = (pb.basis.repr ysub rdim : ℂ) * ((pb.gen : F⟮α⟯) : ℂ) ^ (r : ℕ) at this
      exact this
    calc b = y ^ 3 := hy.symm
      _ = ((pb.basis.repr ysub rdim : ℂ) * α ^ (r : ℕ)) ^ 3 := by rw [hcoe]
      _ = (pb.basis.repr ysub rdim : ℂ) ^ 3 * (α ^ 3) ^ (r : ℕ) := by ring
      _ = (pb.basis.repr ysub rdim : ℂ) ^ 3 * a ^ (r : ℕ) := by rw [hα]

theorem cube_descent_step (F : IntermediateField ℚ ℂ) (hζ : zeta3 ∈ F)
    {a : ℂ} (haF : a ∈ F) (hno : ∀ c ∈ F, c ^ 3 ≠ a)
    {α : ℂ} (hα : α ^ 3 = a)
    {b : ℂ} (hbF : b ∈ F) {y : ℂ} (hyF : y ∈ F⟮α⟯) (hy : y ^ 3 = b) :
    ∃ r : Fin 3, ∃ c ∈ F, b = c ^ 3 * a ^ (r : ℕ) := by
  obtain ⟨_, _, _, _, hdesc⟩ := cubic_step_aux F hζ haF hno hα
  exact hdesc hbF hyF hy

theorem norm3_step (F : IntermediateField ℚ ℂ) (hζ : zeta3 ∈ F)
    {a : ℂ} (haF : a ∈ F) (hno : ∀ c ∈ F, c ^ 3 ≠ a)
    {α : ℂ} (hα : α ^ 3 = a) :
    (∀ {y : ℂ}, y ∈ F⟮α⟯ → y ^ 3 = α → ∃ z ∈ F, z ^ 3 = a) ∧
    (∀ {b y : ℂ}, b ∈ F → y ∈ F⟮α⟯ → ∀ r : Fin 3, b = y ^ 3 * α ^ (r : ℕ) →
      ∃ z ∈ F, b ^ 3 = z ^ 3 * a ^ (r : ℕ)) := by
  obtain ⟨τ, hτ_gen, hτ_cube, hfixed, _⟩ := cubic_step_aux F hζ haF hno hα
  have hα_mem : α ∈ F⟮α⟯ := IntermediateField.mem_adjoin_simple_self F α
  have hτ_α : (τ ⟨α, hα_mem⟩ : ℂ) = zeta3 * α := hτ_gen
  have hτ2_α : (τ (τ ⟨α, hα_mem⟩) : ℂ) = zeta3 ^ 2 * α := by
    have hsplit : τ ⟨α, hα_mem⟩ = algebraMap F F⟮α⟯ ⟨zeta3, hζ⟩ * ⟨α, hα_mem⟩ :=
      Subtype.ext hτ_gen
    rw [hsplit, map_mul, τ.commutes]
    change zeta3 * (τ ⟨α, hα_mem⟩ : ℂ) = _
    rw [hτ_α]; ring
  have norm_mem (y : F⟮α⟯) : ((y * τ y * τ (τ y) : F⟮α⟯) : ℂ) ∈ F := by
    refine hfixed (y * τ y * τ (τ y)) ?_
    rw [map_mul, map_mul, hτ_cube]; ring
  refine ⟨?_, ?_⟩
  · intro y hyF hy3
    let ysub : F⟮α⟯ := ⟨y, hyF⟩
    refine ⟨((ysub * τ ysub * τ (τ ysub) : F⟮α⟯) : ℂ), norm_mem ysub, ?_⟩
    have hy3sub : ysub ^ 3 = ⟨α, hα_mem⟩ := Subtype.ext hy3
    have h1 : (τ ysub : ℂ) ^ 3 = zeta3 * α := by
      have : (τ ysub) ^ 3 = τ (ysub ^ 3) := (map_pow τ ysub 3).symm
      rw [← Subalgebra.coe_pow, this, hy3sub, hτ_α]
    have h2 : (τ (τ ysub) : ℂ) ^ 3 = zeta3 ^ 2 * α := by
      have : (τ (τ ysub)) ^ 3 = τ (τ (ysub ^ 3)) := by rw [map_pow, map_pow]
      rw [← Subalgebra.coe_pow, this, hy3sub, hτ2_α]
    have hy_coe : (ysub : ℂ) = y := rfl
    calc (((ysub * τ ysub * τ (τ ysub) : F⟮α⟯) : ℂ) ^ 3)
        = (ysub : ℂ) ^ 3 * (τ ysub : ℂ) ^ 3 * (τ (τ ysub) : ℂ) ^ 3 := by
          change ((ysub : ℂ) * (τ ysub : ℂ) * (τ (τ ysub) : ℂ)) ^ 3 = _
          ring
      _ = α * (zeta3 * α) * (zeta3 ^ 2 * α) := by rw [hy_coe, hy3, h1, h2]
      _ = zeta3 ^ 3 * α ^ 3 := by ring
      _ = a := by rw [zeta3_cubed, one_mul, hα]
  · intro b y hbF hyF r hbr
    let ysub : F⟮α⟯ := ⟨y, hyF⟩
    refine ⟨((ysub * τ ysub * τ (τ ysub) : F⟮α⟯) : ℂ), norm_mem ysub, ?_⟩
    let bsub : F⟮α⟯ := algebraMap F F⟮α⟯ ⟨b, hbF⟩
    let αsub : F⟮α⟯ := ⟨α, hα_mem⟩
    have hsub : bsub = ysub ^ 3 * αsub ^ (r : ℕ) := Subtype.ext hbr
    have hτ_b : τ bsub = bsub := τ.commutes ⟨b, hbF⟩
    have h1 : bsub = τ (ysub ^ 3 * αsub ^ (r : ℕ)) := by rw [← hsub, hτ_b]
    have h2 : bsub = τ (τ (ysub ^ 3 * αsub ^ (r : ℕ))) := by rw [← h1, hτ_b]
    have hb3_sub : bsub ^ 3 = (ysub ^ 3 * αsub ^ (r : ℕ)) * τ (ysub ^ 3 * αsub ^ (r : ℕ)) *
        τ (τ (ysub ^ 3 * αsub ^ (r : ℕ))) := by
      calc bsub ^ 3 = bsub * bsub * bsub := by ring
        _ = (ysub ^ 3 * αsub ^ (r : ℕ)) * τ (ysub ^ 3 * αsub ^ (r : ℕ)) *
            τ (τ (ysub ^ 3 * αsub ^ (r : ℕ))) :=
          congrArg₂ (· * ·) (congrArg₂ (· * ·) hsub h1) h2
    have hcoe : b ^ 3 = (((ysub ^ 3 * αsub ^ (r : ℕ)) * τ (ysub ^ 3 * αsub ^ (r : ℕ)) *
        τ (τ (ysub ^ 3 * αsub ^ (r : ℕ))) : F⟮α⟯) : ℂ) :=
      congrArg (fun x : F⟮α⟯ => (x : ℂ)) hb3_sub
    rw [hcoe]
    simp only [map_mul, map_pow]
    change y ^ 3 * α ^ (r : ℕ) * ((τ ysub : ℂ) ^ 3 * (τ αsub : ℂ) ^ (r : ℕ)) *
        ((τ (τ ysub) : ℂ) ^ 3 * (τ (τ αsub) : ℂ) ^ (r : ℕ)) = _
    rw [hτ_α, hτ2_α]
    calc y ^ 3 * α ^ (r : ℕ) * ((τ ysub : ℂ) ^ 3 * (zeta3 * α) ^ (r : ℕ)) *
          ((τ (τ ysub) : ℂ) ^ 3 * (zeta3 ^ 2 * α) ^ (r : ℕ))
        = (y * (τ ysub : ℂ) * (τ (τ ysub) : ℂ)) ^ 3 * (zeta3 ^ 3) ^ (r : ℕ) * (α ^ 3) ^ (r : ℕ) := by ring
      _ = ((ysub * τ ysub * τ (τ ysub) : F⟮α⟯) : ℂ) ^ 3 * a ^ (r : ℕ) := by
          rw [zeta3_cubed, one_pow, mul_one, hα]; rfl

theorem norm_cube_tower (F : ℕ → IntermediateField ℚ ℂ) (α : ℕ → ℂ)
    (hζ : zeta3 ∈ F 0) (hα0 : α 0 ∈ F 0) (hα0_ne : α 0 ≠ 0)
    (hno0 : ∀ c ∈ F 0, c ^ 3 ≠ α 0)
    (hstep : ∀ k, α (k + 1) ^ 3 = α k)
    (hfield : ∀ k, F (k + 1) = ((F k)⟮α (k + 1)⟯).restrictScalars ℚ) :
    (∀ k c, c ∈ F k → c ^ 3 ≠ α k) ∧
    (∀ k {b : ℂ}, b ∈ F 0 → b ≠ 0 → ∀ y ∈ F k, y ^ 3 = b →
      ∃ r : Fin 3, ∃ c ∈ F 0, b = c ^ 3 * (α 0) ^ (r : ℕ)) := by
  have hle : ∀ k, F 0 ≤ F k := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [hfield k]
      intro x hx
      exact mem_adjoin_simple_of_mem (ih hx)
  have hζk : ∀ k, zeta3 ∈ F k := fun k => hle k hζ
  have hαk : ∀ k, α k ∈ F k := by
    intro k
    cases k with
    | zero => exact hα0
    | succ m =>
      rw [hfield m]
      exact IntermediateField.mem_adjoin_simple_self (F m) (α (m + 1))
  have hno_k : ∀ k c, c ∈ F k → c ^ 3 ≠ α k := by
    intro k
    induction k with
    | zero => exact hno0
    | succ k ih =>
      intro c hc hcube
      rw [hfield k] at hc
      obtain ⟨z, hzF, hz3⟩ := (norm3_step (F k) (hζk k) (hαk k) ih (hstep k)).1 hc hcube
      exact ih z hzF hz3
  refine ⟨hno_k, ?_⟩
  intro k
  induction k with
  | zero =>
    intro b _ _ y hy0 hy
    exact ⟨0, y, hy0, by simpa using hy.symm⟩
  | succ m ih =>
    intro b hb0 hbne y hym hy
    rw [hfield m] at hym
    obtain ⟨r, c, hcF, hbc⟩ := cube_descent_step (F m) (hζk m) (hαk m) (hno_k m) (hstep m)
      (hle m hb0) hym hy
    fin_cases r
    · simp only [pow_zero, mul_one] at hbc
      exact ih hb0 hbne c hcF hbc.symm
    · cases m with
      | zero => exact ⟨1, c, hcF, hbc⟩
      | succ j =>
        rw [hfield j] at hcF
        obtain ⟨z, hzF, hzb⟩ := (norm3_step (F j) (hζk j) (hαk j) (hno_k j) (hstep j)).2
          (hle j hb0) hcF ⟨1, by decide⟩ hbc
        have hz_ne : z ≠ 0 := by
          intro hz0
          rw [hz0] at hzb
          simp at hzb
          exact hbne hzb
        have hc_cube : (b / z) ^ 3 = α j := by
          have hzb' : b ^ 3 = z ^ 3 * α j := by simpa using hzb
          rw [div_pow, div_eq_iff (pow_ne_zero 3 hz_ne)]
          linear_combination hzb'
        exact False.elim (hno_k j (b / z) ((F j).div_mem (hle j hb0) hzF) hc_cube)
    · cases m with
      | zero => exact ⟨2, c, hcF, hbc⟩
      | succ j =>
        rw [hfield j] at hcF
        obtain ⟨z, hzF, hzb⟩ := (norm3_step (F j) (hζk j) (hαk j) (hno_k j) (hstep j)).2
          (hle j hb0) hcF ⟨2, by decide⟩ hbc
        have hc_cube : (α j * z / b) ^ 3 = α j := by
          simp only at hzb
          rw [div_pow, div_eq_iff (pow_ne_zero 3 hbne)]
          calc (α j * z) ^ 3 = α j * (z ^ 3 * α j ^ 2) := by ring
            _ = α j * b ^ 3 := by rw [← hzb]
        exact False.elim (hno_k j (α j * z / b)
          ((F j).div_mem ((F j).mul_mem (hαk j) hzF) (hle j hb0)) hc_cube)

/-! ## Integral structure `R_int = ℤ[i, ζ_3]`, `6 * x ∈ R_int`, and modular non-cubicity -/

def R_int : Subring ℂ := Subring.closure ({I, zeta3} : Set ℂ)

theorem I_mem_R_int : I ∈ R_int := Subring.subset_closure (by simp)
theorem zeta3_mem_R_int : zeta3 ∈ R_int := Subring.subset_closure (by simp)

theorem alphaI_mem_R_int : alphaI ∈ R_int := by
  rw [alphaI_eq_unit]
  refine R_int.mul_mem (R_int.neg_mem (R_int.add_mem (natCast_mem R_int 2)
    (R_int.mul_mem I_mem_R_int (R_int.sub_mem zeta3_mem_R_int (R_int.pow_mem zeta3_mem_R_int 2)))))
    zeta3_mem_R_int

theorem one_sub_I_mem_R_int : (1 - I) ∈ R_int := R_int.sub_mem R_int.one_mem I_mem_R_int

private lemma three_mul_sq_ne_sq : ∀ (p q : ℤ), 3 * p ^ 2 = q ^ 2 → p = 0 ∧ q = 0 := by
  intro p q h
  have hstrong : ∀ (n : ℕ) (p q : ℤ), p.natAbs + q.natAbs ≤ n → 3 * p ^ 2 = q ^ 2 → p = 0 ∧ q = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro p q hle h
      by_cases hp0 : p = 0
      · subst hp0; simp at h; symm at h; exact ⟨rfl, sq_eq_zero_iff.mp h⟩
      · have h3q2 : (3 : ℤ) ∣ q ^ 2 := ⟨p ^ 2, by linarith⟩
        have h3p : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
        have h3q : (3 : ℤ) ∣ q := (h3p.dvd_or_dvd (by simpa [sq] using h3q2)).elim id id
        obtain ⟨q', rfl⟩ := h3q
        have hp2 : p ^ 2 = 3 * q' ^ 2 := by linarith
        have h3p2 : (3 : ℤ) ∣ p ^ 2 := ⟨q' ^ 2, by linarith⟩
        have h3p' : (3 : ℤ) ∣ p := (h3p.dvd_or_dvd (by simpa [sq] using h3p2)).elim id id
        obtain ⟨p', rfl⟩ := h3p'
        have heq' : 3 * p' ^ 2 = q' ^ 2 := by linarith
        have hlt : p'.natAbs + q'.natAbs < n := by omega
        obtain ⟨rfl, rfl⟩ := ih (p'.natAbs + q'.natAbs) hlt p' q' le_rfl heq'
        exact ⟨by simp, by simp⟩
  exact hstrong (p.natAbs + q.natAbs) p q le_rfl h

theorem rat_basis_linearIndependent :
    LinearIndependent ℚ ![1, I, zeta3, I * zeta3] := by
  rw [Fintype.linearIndependent_iff]
  intro f hf
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three] at hf
  have hf' : (f 0 : ℂ) + (f 1 : ℂ) * I + (f 2 : ℂ) * ((-1 + Real.sqrt 3 * I) / 2) +
      (f 3 : ℂ) * (I * ((-1 + Real.sqrt 3 * I) / 2)) = 0 := by
    simpa [Algebra.smul_def, zeta3] using hf
  have hre := congrArg Complex.re hf'
  have him := congrArg Complex.im hf'
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
    Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im, Complex.ratCast_re,
    Complex.ratCast_im, zero_mul, mul_zero, sub_zero, add_zero, zero_add, mul_one,
    neg_zero, Complex.zero_re, Complex.zero_im] at hre him
  have h3d : (f 3 : ℝ) * Real.sqrt 3 = 2 * (f 0 : ℝ) - (f 2 : ℝ) := by linarith
  have h3c : (f 2 : ℝ) * Real.sqrt 3 = (f 3 : ℝ) - 2 * (f 1 : ℝ) := by linarith
  have hsq_rat (u v : ℚ) (h : (u : ℝ) * Real.sqrt 3 = (v : ℝ)) : u = 0 ∧ v = 0 := by
    have hsq : 3 * (u : ℝ) ^ 2 = (v : ℝ) ^ 2 := by
      calc 3 * (u : ℝ) ^ 2 = (u : ℝ) ^ 2 * (Real.sqrt 3) ^ 2 := by
            rw [Real.sq_sqrt (by norm_num)]; ring
        _ = ((u : ℝ) * Real.sqrt 3) ^ 2 := by ring
        _ = (v : ℝ) ^ 2 := by rw [h]
    have hsqq : 3 * u ^ 2 = v ^ 2 := by exact_mod_cast hsq
    have hden_u : (u.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr u.pos.ne'
    have hden_v : (v.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr v.pos.ne'
    have hz : 3 * (u.num * v.den) ^ 2 = (v.num * u.den) ^ 2 := by
      have hu : u * (u.den : ℚ) = u.num := Rat.mul_den_eq_num u
      have hv : v * (v.den : ℚ) = v.num := Rat.mul_den_eq_num v
      have hq : 3 * (u.num * (v.den : ℚ)) ^ 2 = (v.num * (u.den : ℚ)) ^ 2 := by
        calc 3 * (u.num * (v.den : ℚ)) ^ 2 = 3 * ((u * u.den) * v.den) ^ 2 := by rw [hu]
          _ = (3 * u ^ 2) * u.den ^ 2 * v.den ^ 2 := by ring
          _ = v ^ 2 * u.den ^ 2 * v.den ^ 2 := by rw [hsqq]
          _ = ((v * v.den) * u.den) ^ 2 := by ring
          _ = (v.num * (u.den : ℚ)) ^ 2 := by rw [hv]
      exact_mod_cast hq
    obtain ⟨hu0, hv0⟩ := three_mul_sq_ne_sq (u.num * v.den) (v.num * u.den) hz
    have hu_num : u.num = 0 := (mul_eq_zero.mp hu0).resolve_right hden_v
    have hv_num : v.num = 0 := (mul_eq_zero.mp hv0).resolve_right hden_u
    exact ⟨Rat.num_eq_zero.mp hu_num, Rat.num_eq_zero.mp hv_num⟩
  obtain ⟨hf3, h20⟩ := hsq_rat (f 3) (2 * f 0 - f 2) (by push_cast; exact h3d)
  obtain ⟨hf2, h31⟩ := hsq_rat (f 2) (f 3 - 2 * f 1) (by push_cast; exact h3c)
  have hf0 : f 0 = 0 := by
    have : 2 * f 0 - f 2 = 0 := h20
    rw [hf2, sub_zero] at this
    exact (mul_eq_zero.mp this).resolve_left (by decide)
  have hf1 : f 1 = 0 := by
    have : f 3 - 2 * f 1 = 0 := h31
    rw [hf3, zero_sub, neg_eq_zero] at this
    exact (mul_eq_zero.mp this).resolve_left (by decide)
  intro i
  fin_cases i <;> assumption

private lemma mul_identity_comm {A : Type*} [CommRing A] {i z : A}
    (hi : i ^ 2 + 1 = 0) (hz : z ^ 2 + z + 1 = 0) (a1 b1 c1 d1 a2 b2 c2 d2 : A) :
    (a1 + b1 * i + c1 * z + d1 * (i * z)) * (a2 + b2 * i + c2 * z + d2 * (i * z)) =
      (a1 * a2 - b1 * b2 - c1 * c2 + d1 * d2)
      + (a1 * b2 + b1 * a2 - c1 * d2 - d1 * c2) * i
      + (a1 * c2 + c1 * a2 - c1 * c2 - b1 * d2 - d1 * b2 + d1 * d2) * z
      + (a1 * d2 + d1 * a2 + b1 * c2 + c1 * b2 - c1 * d2 - d1 * c2) * (i * z) := by
  linear_combination ((c1 * d2 + d1 * c2) * i + (c1 * c2 - d1 * d2)) * hz +
    (b1 * b2 + (b1 * d2 + d1 * b2) * z + d1 * d2 * z ^ 2) * hi

theorem mem_K0_basis {x : ℂ} (hx : x ∈ K0) :
    ∃ a b c d : ℚ, x = (a : ℂ) + (b : ℂ) * I + (c : ℂ) * zeta3 + (d : ℂ) * (I * zeta3) := by
  have hi0 : I ^ 2 + 1 = 0 := by rw [I_sq]; ring
  let S : Subalgebra ℚ ℂ := {
    carrier := Submodule.span ℚ ({1, I, zeta3, I * zeta3} : Set ℂ)
    add_mem' := Submodule.add_mem _
    zero_mem' := Submodule.zero_mem _
    algebraMap_mem' := fun q => by
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ q (Submodule.subset_span (by simp))
    mul_mem' := by
      intro x y hx hy
      induction hx using Submodule.span_induction with
      | mem u hu =>
        induction hy using Submodule.span_induction with
        | mem v hv =>
          have hz2 : zeta3 ^ 2 = -zeta3 - 1 := by linear_combination zeta3_sq_add
          rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
          · exact Submodule.subset_span (by simp)
          · exact Submodule.subset_span (by simp)
          · exact Submodule.subset_span (by simp)
          · exact Submodule.subset_span (by simp)
          · exact Submodule.subset_span (by simp)
          · rw [← sq, I_sq]; exact Submodule.neg_mem _ (Submodule.subset_span (by simp))
          · exact Submodule.subset_span (by simp)
          · rw [show I * (I * zeta3) = I ^ 2 * zeta3 by ring, I_sq, neg_one_mul]
            exact Submodule.neg_mem _ (Submodule.subset_span (by simp))
          · exact Submodule.subset_span (by simp)
          · rw [mul_comm zeta3 I]; exact Submodule.subset_span (by simp)
          · rw [← sq, hz2, sub_eq_add_neg]
            exact Submodule.add_mem _ (Submodule.neg_mem _ (Submodule.subset_span (by simp)))
              (Submodule.neg_mem _ (Submodule.subset_span (by simp)))
          · rw [show zeta3 * (I * zeta3) = -(I * zeta3) - I by linear_combination I * zeta3_sq_add]
            exact Submodule.sub_mem _ (Submodule.neg_mem _ (Submodule.subset_span (by simp)))
              (Submodule.subset_span (by simp))
          · exact Submodule.subset_span (by simp)
          · rw [show I * zeta3 * I = -zeta3 by linear_combination zeta3 * hi0]
            exact Submodule.neg_mem _ (Submodule.subset_span (by simp))
          · rw [show I * zeta3 * zeta3 = -(I * zeta3) - I by linear_combination I * zeta3_sq_add]
            exact Submodule.sub_mem _ (Submodule.neg_mem _ (Submodule.subset_span (by simp)))
              (Submodule.subset_span (by simp))
          · have hiz : (I * zeta3) * (I * zeta3) = zeta3 + 1 := by
              rw [show (I * zeta3) * (I * zeta3) = I ^ 2 * zeta3 ^ 2 by ring, I_sq]
              linear_combination -zeta3_sq_add
            rw [hiz]
            exact Submodule.add_mem _ (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
        | zero => simp
        | add _ _ _ _ ih1 ih2 => rw [mul_add]; exact Submodule.add_mem _ ih1 ih2
        | smul q _ _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ q ih
      | zero => simp
      | add _ _ _ _ ih1 ih2 => rw [add_mul]; exact Submodule.add_mem _ ih1 ih2
      | smul q _ _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ q ih
  }
  have hS_fin : Module.Finite ℚ S := by
    change Module.Finite ℚ (Submodule.span ℚ ({1, I, zeta3, I * zeta3} : Set ℂ))
    exact Module.Finite.span_of_finite ℚ (by simp)
  let F : IntermediateField ℚ ℂ := {
    S with
    inv_mem' := fun x hxS => by
      by_cases hx0 : x = 0
      · subst hx0; simp
      · let mulx : S →ₗ[ℚ] S := LinearMap.mulLeft ℚ ⟨x, hxS⟩
        have hinj : Function.Injective mulx := fun a b hab => by
          have : x * (a : ℂ) = x * (b : ℂ) := congrArg Subtype.val hab
          exact Subtype.ext (mul_left_cancel₀ hx0 this)
        obtain ⟨y, hy⟩ := mulx.surjective_of_injective hinj 1
        have hy_eq : x * (y : ℂ) = 1 := congrArg Subtype.val hy
        rw [inv_eq_of_mul_eq_one_right hy_eq]; exact y.2
  }
  have hK0F : K0 ≤ F := by
    rw [K0, IntermediateField.adjoin_le_iff]
    intro z hz
    rcases hz with rfl | rfl <;> exact Submodule.subset_span (by simp)
  have hxS : x ∈ Submodule.span ℚ ({1, I, zeta3, I * zeta3} : Set ℂ) := hK0F hx
  rw [show ({1, I, zeta3, I * zeta3} : Set ℂ) = Set.range ![1, I, zeta3, I * zeta3] by
    ext z; simp; tauto] at hxS
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hxS
  refine ⟨c 0, c 1, c 2, c 3, ?_⟩
  rw [← hc]
  simp [Finsupp.sum_fintype, Fin.sum_univ_four, Algebra.smul_def]

theorem rat_coords_unique {a1 b1 c1 d1 a2 b2 c2 d2 : ℚ}
    (h : (a1 : ℂ) + b1 * I + c1 * zeta3 + d1 * (I * zeta3) =
         (a2 : ℂ) + b2 * I + c2 * zeta3 + d2 * (I * zeta3)) :
    a1 = a2 ∧ b1 = b2 ∧ c1 = c2 ∧ d1 = d2 := by
  have h0 := Fintype.linearIndependent_iff.mp rat_basis_linearIndependent
    ![a1 - a2, b1 - b2, c1 - c2, d1 - d2] (by
      rw [Fin.sum_univ_four]
      simp [Algebra.smul_def]
      linear_combination h)
  exact ⟨sub_eq_zero.mp (h0 0), sub_eq_zero.mp (h0 1), sub_eq_zero.mp (h0 2), sub_eq_zero.mp (h0 3)⟩

theorem R_int_eq_span_int :
    ∀ x ∈ R_int, ∃ a b c d : ℤ, x = a + b * I + c * zeta3 + d * (I * zeta3) := by
  intro x hx
  have hi0 : I ^ 2 + 1 = 0 := by rw [I_sq]; ring
  let M : Subring ℂ := {
    carrier := {x : ℂ | ∃ a b c d : ℤ, x = a + b * I + c * zeta3 + d * (I * zeta3)}
    zero_mem' := ⟨0, 0, 0, 0, by simp⟩
    one_mem' := ⟨1, 0, 0, 0, by simp⟩
    add_mem' := by
      rintro _ _ ⟨a1, b1, c1, d1, rfl⟩ ⟨a2, b2, c2, d2, rfl⟩
      exact ⟨a1 + a2, b1 + b2, c1 + c2, d1 + d2, by push_cast; ring⟩
    neg_mem' := by
      rintro _ ⟨a, b, c, d, rfl⟩
      exact ⟨-a, -b, -c, -d, by push_cast; ring⟩
    mul_mem' := by
      rintro _ _ ⟨a1, b1, c1, d1, rfl⟩ ⟨a2, b2, c2, d2, rfl⟩
      refine ⟨a1*a2 - b1*b2 - c1*c2 + d1*d2,
              a1*b2 + b1*a2 - c1*d2 - d1*c2,
              a1*c2 + c1*a2 - c1*c2 - b1*d2 - d1*b2 + d1*d2,
              a1*d2 + d1*a2 + b1*c2 + c1*b2 - c1*d2 - d1*c2, ?_⟩
      push_cast
      exact mul_identity_comm hi0 zeta3_sq_add a1 b1 c1 d1 a2 b2 c2 d2
  }
  have hle : R_int ≤ M := by
    rw [R_int, Subring.closure_le]
    intro z hz
    rcases hz with rfl | rfl
    · exact ⟨0, 1, 0, 0, by simp⟩
    · exact ⟨0, 0, 1, 0, by simp⟩
  exact hle hx

theorem span_int_mem_R_int (a b c d : ℤ) :
    (a : ℂ) + b * I + c * zeta3 + d * (I * zeta3) ∈ R_int :=
  R_int.add_mem (R_int.add_mem (R_int.add_mem (intCast_mem R_int a)
    (R_int.mul_mem (intCast_mem R_int b) I_mem_R_int))
    (R_int.mul_mem (intCast_mem R_int c) zeta3_mem_R_int))
    (R_int.mul_mem (intCast_mem R_int d) (R_int.mul_mem I_mem_R_int zeta3_mem_R_int))

def intCoords (x : R_int) : Fin 4 → ℤ :=
  let h := R_int_eq_span_int x.1 x.2
  ![h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose,
    h.choose_spec.choose_spec.choose_spec.choose]

lemma intCoords_spec (x : R_int) :
    (x : ℂ) = (intCoords x 0 : ℂ) + intCoords x 1 * I + intCoords x 2 * zeta3 +
      intCoords x 3 * (I * zeta3) := by
  simpa [intCoords] using
    (R_int_eq_span_int x.1 x.2).choose_spec.choose_spec.choose_spec.choose_spec

lemma intCoords_eq_of (x : R_int) {a b c d : ℤ}
    (hx : (x : ℂ) = (a : ℂ) + b * I + c * zeta3 + d * (I * zeta3)) :
    intCoords x 0 = a ∧ intCoords x 1 = b ∧ intCoords x 2 = c ∧ intCoords x 3 = d := by
  have hu := rat_coords_unique (a1 := intCoords x 0) (b1 := intCoords x 1)
    (c1 := intCoords x 2) (d1 := intCoords x 3)
    (a2 := a) (b2 := b) (c2 := c) (d2 := d)
    (by push_cast; exact (intCoords_spec x).symm.trans hx)
  exact ⟨by exact_mod_cast hu.1, by exact_mod_cast hu.2.1,
    by exact_mod_cast hu.2.2.1, by exact_mod_cast hu.2.2.2⟩

private lemma isIntegral_map_ringHom {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    {x : A} (hx : IsIntegral ℤ x) : IsIntegral ℤ (f x) := by
  obtain ⟨p, hpm, hp0⟩ := hx
  refine ⟨p, hpm, ?_⟩
  have h1 : eval₂ (algebraMap ℤ B) (f x) p = f (eval₂ (algebraMap ℤ A) x p) := by
    rw [Polynomial.hom_eval₂]
    congr 1
    exact RingHom.ext_int _ _
  rw [h1, hp0, map_zero]

private lemma star_zeta3 : starRingEnd ℂ zeta3 = zeta3 ^ 2 := by
  have hc : starRingEnd ℂ zeta3 = (-1 - Real.sqrt 3 * I) / 2 := by
    unfold zeta3
    simp only [map_div₀, map_add, map_neg, map_one, map_mul, Complex.conj_ofReal, Complex.conj_I,
      map_ofNat]
    ring
  rw [hc]
  have h1 : ((-1 - (Real.sqrt 3 : ℂ) * I) / 2) = -zeta3 - 1 := by
    unfold zeta3; ring
  rw [h1]
  linear_combination -zeta3_sq_add

private lemma rat_isIntegral_int {q : ℚ} (hq : IsIntegral ℤ (q : ℂ)) : ∃ z : ℤ, q = z := by
  have hq' : IsIntegral ℤ q := by
    obtain ⟨p, hpm, hp0⟩ := hq
    refine ⟨p, hpm, (algebraMap ℚ ℂ).injective ?_⟩
    rw [map_zero, Polynomial.hom_eval₂]
    have hc : (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) = algebraMap ℤ ℂ := RingHom.ext_int _ _
    rw [hc]
    exact hp0
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq'
  exact ⟨z, hz.symm⟩

private lemma three_mul_of_isIntegral_K1 {u v : ℚ} (huv : IsIntegral ℤ ((u : ℂ) + v * zeta3)) :
    ∃ a b : ℤ, 3 * u = a ∧ 3 * v = b := by
  let y : ℂ := u + v * zeta3
  have hy_star : IsIntegral ℤ (starRingEnd ℂ y) := isIntegral_map_ringHom (starRingEnd ℂ) huv
  have hq : ∀ r : ℚ, starRingEnd ℂ (r : ℂ) = (r : ℂ) := fun r => map_ratCast (starRingEnd ℂ) r
  have hsum1 : (y + starRingEnd ℂ y) = ((2 * u - v : ℚ) : ℂ) := by
    dsimp [y]
    simp only [map_add, map_mul, hq u, hq v, star_zeta3]
    push_cast
    linear_combination (v : ℂ) * zeta3_sq_add
  obtain ⟨m1, hm1⟩ := rat_isIntegral_int (hsum1 ▸ huv.add hy_star)
  have hz_int : IsIntegral ℤ zeta3 := ⟨X ^ 2 + X + 1, by monicity!, by simpa using zeta3_sq_add⟩
  have hyz : IsIntegral ℤ (y * (-zeta3 ^ 2)) := huv.mul (hz_int.pow 2).neg
  have hsum2 : (y * (-zeta3 ^ 2) + starRingEnd ℂ (y * (-zeta3 ^ 2))) = ((u - 2 * v : ℚ) : ℂ) := by
    dsimp [y]
    simp only [map_mul, map_neg, map_pow, map_add, hq u, hq v, star_zeta3]
    push_cast
    rw [show (zeta3 ^ 2) ^ 2 = zeta3 * zeta3 ^ 3 by ring, zeta3_cubed, mul_one]
    linear_combination -(u : ℂ) * zeta3_sq_add - 2 * (v : ℂ) * zeta3_cubed
  obtain ⟨m2, hm2⟩ := rat_isIntegral_int
    (hsum2 ▸ hyz.add (isIntegral_map_ringHom (starRingEnd ℂ) hyz))
  refine ⟨2 * m1 - m2, m1 - 2 * m2, ?_, ?_⟩
  · push_cast [← hm1, ← hm2]; ring
  · push_cast [← hm1, ← hm2]; ring

private lemma mem_K1_basis (z : ℂ) (hz : z ∈ IntermediateField.adjoin ℚ ({zeta3} : Set ℂ)) :
    ∃ u v : ℚ, z = (u : ℂ) + (v : ℂ) * zeta3 := by
  let S1 : Subalgebra ℚ ℂ := {
    carrier := Submodule.span ℚ ({1, zeta3} : Set ℂ)
    add_mem' := Submodule.add_mem _
    zero_mem' := Submodule.zero_mem _
    algebraMap_mem' := fun q => by
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ q (Submodule.subset_span (by simp))
    mul_mem' := by
      intro u v hu hv
      induction hu using Submodule.span_induction with
      | mem u0 hu0 =>
        induction hv using Submodule.span_induction with
        | mem v0 hv0 =>
          have hz2 : zeta3 ^ 2 = -zeta3 - 1 := by linear_combination zeta3_sq_add
          rcases hu0 with rfl | rfl <;> rcases hv0 with rfl | rfl
          · exact Submodule.subset_span (by simp)
          · exact Submodule.subset_span (by simp)
          · exact Submodule.subset_span (by simp)
          · rw [← sq, hz2, sub_eq_add_neg]
            exact Submodule.add_mem _ (Submodule.neg_mem _ (Submodule.subset_span (by simp)))
              (Submodule.neg_mem _ (Submodule.subset_span (by simp)))
        | zero => simp
        | add _ _ _ _ ih1 ih2 => rw [mul_add]; exact Submodule.add_mem _ ih1 ih2
        | smul q _ _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ q ih
      | zero => simp
      | add _ _ _ _ ih1 ih2 => rw [add_mul]; exact Submodule.add_mem _ ih1 ih2
      | smul q _ _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ q ih
  }
  have hS1_fin : Module.Finite ℚ S1 := by
    change Module.Finite ℚ (Submodule.span ℚ ({1, zeta3} : Set ℂ))
    exact Module.Finite.span_of_finite ℚ (by simp)
  let F1 : IntermediateField ℚ ℂ := {
    S1 with
    inv_mem' := fun u huS => by
      by_cases hu0 : u = 0
      · subst hu0; simp
      · let mulu : S1 →ₗ[ℚ] S1 := LinearMap.mulLeft ℚ ⟨u, huS⟩
        have hinj : Function.Injective mulu := fun p q hpq => by
          have : u * (p : ℂ) = u * (q : ℂ) := congrArg Subtype.val hpq
          exact Subtype.ext (mul_left_cancel₀ hu0 this)
        obtain ⟨y, hy⟩ := mulu.surjective_of_injective hinj 1
        have hy_eq : u * (y : ℂ) = 1 := congrArg Subtype.val hy
        rw [inv_eq_of_mul_eq_one_right hy_eq]; exact y.2
  }
  have hle1 : IntermediateField.adjoin ℚ ({zeta3} : Set ℂ) ≤ F1 := by
    rw [IntermediateField.adjoin_le_iff]
    intro w hw; simp at hw; subst hw; exact Submodule.subset_span (by simp)
  have hzS : z ∈ Submodule.span ℚ ({1, zeta3} : Set ℂ) := hle1 hz
  rw [show ({1, zeta3} : Set ℂ) = Set.range ![1, zeta3] by ext w; simp; tauto] at hzS
  obtain ⟨w, hw⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hzS
  refine ⟨w 0, w 1, ?_⟩
  rw [← hw]; simp [Finsupp.sum_fintype, Fin.sum_univ_two, Algebra.smul_def]

private lemma eval₂_add_mul_I (u v : ℂ) (hu : u ∈ IntermediateField.adjoin ℚ ({zeta3} : Set ℂ))
    (hv : v ∈ IntermediateField.adjoin ℚ ({zeta3} : Set ℂ)) (p : ℤ[X]) :
    ∃ A B : ℂ, A ∈ IntermediateField.adjoin ℚ ({zeta3} : Set ℂ) ∧
      B ∈ IntermediateField.adjoin ℚ ({zeta3} : Set ℂ) ∧
      p.eval₂ (algebraMap ℤ ℂ) (u + v * I) = A + B * I ∧
      p.eval₂ (algebraMap ℤ ℂ) (u - v * I) = A - B * I := by
  let K1 := IntermediateField.adjoin ℚ ({zeta3} : Set ℂ)
  have hI0 : I ^ 2 + 1 = 0 := by rw [I_sq]; ring
  have hpow : ∀ n : ℕ, ∃ A B : ℂ, A ∈ K1 ∧ B ∈ K1 ∧
      (u + v * I) ^ n = A + B * I ∧ (u - v * I) ^ n = A - B * I := by
    intro n
    induction n with
    | zero => exact ⟨1, 0, K1.one_mem, K1.zero_mem, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨A, B, hA, hB, hp, hm⟩ := ih
      refine ⟨A * u - B * v, A * v + B * u, K1.sub_mem (K1.mul_mem hA hu) (K1.mul_mem hB hv),
        K1.add_mem (K1.mul_mem hA hv) (K1.mul_mem hB hu), ?_, ?_⟩
      · rw [pow_succ, hp]
        linear_combination B * v * hI0
      · rw [pow_succ, hm]
        linear_combination B * v * hI0
  choose Afn Bfn hspec using hpow
  refine ⟨∑ n ∈ p.support, (p.coeff n : ℂ) * Afn n,
    ∑ n ∈ p.support, (p.coeff n : ℂ) * Bfn n, ?_, ?_, ?_, ?_⟩
  · exact sum_mem fun n _ => K1.mul_mem (intCast_mem K1 (p.coeff n)) (hspec n).1
  · exact sum_mem fun n _ => K1.mul_mem (intCast_mem K1 (p.coeff n)) (hspec n).2.1
  · rw [eval₂_eq_sum, Polynomial.sum_def]
    calc ∑ e ∈ p.support, (algebraMap ℤ ℂ) (p.coeff e) * (u + v * I) ^ e
        = ∑ e ∈ p.support, (p.coeff e : ℂ) * (Afn e + Bfn e * I) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [eq_intCast, (hspec e).2.2.1]
      _ = (∑ e ∈ p.support, (p.coeff e : ℂ) * Afn e) +
            (∑ e ∈ p.support, (p.coeff e : ℂ) * Bfn e) * I := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
  · rw [eval₂_eq_sum, Polynomial.sum_def]
    calc ∑ e ∈ p.support, (algebraMap ℤ ℂ) (p.coeff e) * (u - v * I) ^ e
        = ∑ e ∈ p.support, (p.coeff e : ℂ) * (Afn e - Bfn e * I) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [eq_intCast, (hspec e).2.2.2]
      _ = (∑ e ∈ p.support, (p.coeff e : ℂ) * Afn e) -
            (∑ e ∈ p.support, (p.coeff e : ℂ) * Bfn e) * I := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, mul_assoc]

theorem six_mul_mem_R_int {x : ℂ} (hx : x ∈ K0) (hx_int : IsIntegral ℤ x) :
    6 * x ∈ R_int := by
  obtain ⟨a, b, c, d, rfl⟩ := mem_K0_basis hx
  let K1 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({zeta3} : Set ℂ)
  have hI_not_K1 : I ∉ K1 := by
    intro hIK
    obtain ⟨u, v, huv⟩ := mem_K1_basis I hIK
    obtain ⟨_, h1, _, _⟩ := rat_coords_unique (a1 := 0) (b1 := 1) (c1 := 0) (d1 := 0)
      (a2 := u) (b2 := 0) (c2 := v) (d2 := 0) (by simpa using huv)
    norm_num at h1
  have hζ_K1 : zeta3 ∈ K1 := subset_adjoin ℚ ({zeta3} : Set ℂ) (by simp)
  let u : ℂ := (a : ℂ) + c * zeta3
  let v : ℂ := (b : ℂ) + d * zeta3
  have huK1 : u ∈ K1 := K1.add_mem (algebraMap ℚ K1 a).2 (K1.mul_mem (algebraMap ℚ K1 c).2 hζ_K1)
  have hvK1 : v ∈ K1 := K1.add_mem (algebraMap ℚ K1 b).2 (K1.mul_mem (algebraMap ℚ K1 d).2 hζ_K1)
  have hplus : (a : ℂ) + b * I + c * zeta3 + d * (I * zeta3) = u + v * I := by dsimp [u, v]; ring
  have hconj_int : IsIntegral ℤ (u - v * I) := by
    obtain ⟨p, hpm, hp0⟩ := hx_int
    rw [hplus] at hp0
    obtain ⟨A, B, hAK1, hBK1, hAp, hAm⟩ := eval₂_add_mul_I u v huK1 hvK1 p
    have hAB0 : A + B * I = 0 := hAp.symm.trans hp0
    have hB0 : B = 0 := by
      by_contra hBn
      have hIK : I ∈ K1 := by
        have hIeq : I = -A / B := by
          apply mul_right_cancel₀ hBn
          rw [div_mul_cancel₀ (-A) hBn]
          linear_combination hAB0
        rw [hIeq]
        exact K1.div_mem (K1.neg_mem hAK1) hBK1
      exact hI_not_K1 hIK
    have hA0 : A = 0 := by rw [hB0, zero_mul, add_zero] at hAB0; exact hAB0
    refine ⟨p, hpm, ?_⟩
    rw [hAm, hA0, hB0]; ring
  have h_y0_int : IsIntegral ℤ (((2 * a : ℚ) : ℂ) + ((2 * c : ℚ) : ℂ) * zeta3) := by
    have hsum : (a : ℂ) + b * I + c * zeta3 + d * (I * zeta3) + (u - v * I) =
        ((2 * a : ℚ) : ℂ) + ((2 * c : ℚ) : ℂ) * zeta3 := by
      dsimp [u, v]; push_cast; ring
    rw [← hsum]; exact hx_int.add hconj_int
  have hI_int_Z : IsIntegral ℤ (-I) := ⟨X ^ 2 + 1, by monicity!, by simp [I_sq]⟩
  have h_y1_int : IsIntegral ℤ (((2 * b : ℚ) : ℂ) + ((2 * d : ℚ) : ℂ) * zeta3) := by
    have hdiff : ((a : ℂ) + b * I + c * zeta3 + d * (I * zeta3) - (u - v * I)) * (-I) =
        ((2 * b : ℚ) : ℂ) + ((2 * d : ℚ) : ℂ) * zeta3 := by
      have hI2 : I ^ 2 = -1 := I_sq
      calc ((a : ℂ) + b * I + c * zeta3 + d * (I * zeta3) - (u - v * I)) * (-I)
          = -2 * ((b : ℂ) + d * zeta3) * I ^ 2 := by dsimp [u, v]; ring
        _ = ((2 * b : ℚ) : ℂ) + ((2 * d : ℚ) : ℂ) * zeta3 := by
            rw [hI2]; push_cast; ring
    rw [← hdiff]; exact (hx_int.sub hconj_int).mul hI_int_Z
  obtain ⟨ma, mc, hma, hmc⟩ := three_mul_of_isIntegral_K1 h_y0_int
  obtain ⟨mb, md, hmb, hmd⟩ := three_mul_of_isIntegral_K1 h_y1_int
  have ha6 : (6 : ℂ) * a = (ma : ℂ) := by
    have : 6 * a = (ma : ℚ) := by linarith
    exact_mod_cast this
  have hb6 : (6 : ℂ) * b = (mb : ℂ) := by
    have : 6 * b = (mb : ℚ) := by linarith
    exact_mod_cast this
  have hc6 : (6 : ℂ) * c = (mc : ℂ) := by
    have : 6 * c = (mc : ℚ) := by linarith
    exact_mod_cast this
  have hd6 : (6 : ℂ) * d = (md : ℂ) := by
    have : 6 * d = (md : ℚ) := by linarith
    exact_mod_cast this
  have h6 : 6 * ((a : ℂ) + b * I + c * zeta3 + d * (I * zeta3)) =
      (ma : ℂ) + mb * I + mc * zeta3 + md * (I * zeta3) := by
    rw [← ha6, ← hb6, ← hc6, ← hd6]; ring
  rw [h6]
  exact span_int_mem_R_int ma mb mc md

/-- Reduction ring homomorphism `R_int →+* ZMod p` sending `I ↦ ip`, `zeta3 ↦ zp`. -/
def redMod (p : ℕ) [NeZero p] (ip zp : ZMod p) (hi : ip ^ 2 + 1 = 0) (hz : zp ^ 2 + zp + 1 = 0) :
    R_int →+* ZMod p where
  toFun x :=
    (intCoords x 0 : ZMod p) + intCoords x 1 * ip + intCoords x 2 * zp +
      intCoords x 3 * (ip * zp)
  map_one' := by
    obtain ⟨h0, h1, h2, h3⟩ := intCoords_eq_of 1 (a := 1) (b := 0) (c := 0) (d := 0)
      (by change (1 : ℂ) = _; simp)
    rw [h0, h1, h2, h3]; simp
  map_zero' := by
    obtain ⟨h0, h1, h2, h3⟩ := intCoords_eq_of 0 (a := 0) (b := 0) (c := 0) (d := 0)
      (by change (0 : ℂ) = _; simp)
    rw [h0, h1, h2, h3]; simp
  map_add' x y := by
    obtain ⟨h0, h1, h2, h3⟩ := intCoords_eq_of (x + y)
      (a := intCoords x 0 + intCoords y 0) (b := intCoords x 1 + intCoords y 1)
      (c := intCoords x 2 + intCoords y 2) (d := intCoords x 3 + intCoords y 3)
      (by
        show (x : ℂ) + (y : ℂ) = _
        rw [intCoords_spec x, intCoords_spec y]
        push_cast; ring)
    rw [h0, h1, h2, h3]; push_cast; ring
  map_mul' x y := by
    have hi0 : I ^ 2 + 1 = 0 := by rw [I_sq]; ring
    obtain ⟨h0, h1, h2, h3⟩ := intCoords_eq_of (x * y)
      (a := intCoords x 0 * intCoords y 0 - intCoords x 1 * intCoords y 1 -
            intCoords x 2 * intCoords y 2 + intCoords x 3 * intCoords y 3)
      (b := intCoords x 0 * intCoords y 1 + intCoords x 1 * intCoords y 0 -
            intCoords x 2 * intCoords y 3 - intCoords x 3 * intCoords y 2)
      (c := intCoords x 0 * intCoords y 2 + intCoords x 2 * intCoords y 0 -
            intCoords x 2 * intCoords y 2 - intCoords x 1 * intCoords y 3 -
            intCoords x 3 * intCoords y 1 + intCoords x 3 * intCoords y 3)
      (d := intCoords x 0 * intCoords y 3 + intCoords x 3 * intCoords y 0 +
            intCoords x 1 * intCoords y 2 + intCoords x 2 * intCoords y 1 -
            intCoords x 2 * intCoords y 3 - intCoords x 3 * intCoords y 2)
      (by
        show (x : ℂ) * (y : ℂ) = _
        rw [intCoords_spec x, intCoords_spec y]
        push_cast
        exact mul_identity_comm hi0 zeta3_sq_add (intCoords x 0 : ℂ) (intCoords x 1)
          (intCoords x 2) (intCoords x 3) (intCoords y 0) (intCoords y 1)
          (intCoords y 2) (intCoords y 3))
    rw [h0, h1, h2, h3]; push_cast
    exact (mul_identity_comm hi hz (intCoords x 0 : ZMod p) (intCoords x 1)
      (intCoords x 2) (intCoords x 3) (intCoords y 0) (intCoords y 1)
      (intCoords y 2) (intCoords y 3)).symm

@[simp] theorem redMod_apply_span (p : ℕ) [NeZero p] (ip zp : ZMod p) (hi : ip ^ 2 + 1 = 0)
    (hz : zp ^ 2 + zp + 1 = 0) (a b c d : ℤ) :
    redMod p ip zp hi hz ⟨(a : ℂ) + b * I + c * zeta3 + d * (I * zeta3),
      span_int_mem_R_int a b c d⟩ = (a : ZMod p) + b * ip + c * zp + d * (ip * zp) := by
  obtain ⟨h0, h1, h2, h3⟩ := intCoords_eq_of ⟨_, span_int_mem_R_int a b c d⟩
    (a := a) (b := b) (c := c) (d := d) rfl
  rw [show (redMod p ip zp hi hz ⟨_, span_int_mem_R_int a b c d⟩) = _ from rfl]
  simp only [redMod, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [h0, h1, h2, h3]

private lemma isIntegral_of_mem_R_int {x : ℂ} (hx : x ∈ R_int) : IsIntegral ℤ x := by
  have hI : IsIntegral ℤ I := ⟨X ^ 2 + 1, by monicity!, by simp [I_sq]⟩
  have hZ : IsIntegral ℤ zeta3 := ⟨X ^ 2 + X + 1, by monicity!, by simpa using zeta3_sq_add⟩
  have hle : R_int ≤ (integralClosure ℤ ℂ).toSubring := by
    rw [R_int, Subring.closure_le]
    intro z hz
    rcases hz with rfl | rfl
    · exact hI
    · exact hZ
  exact hle hx

private lemma isIntegral_of_pow_three {x b : ℂ} (hb : b ∈ R_int) (h : x ^ 3 = b) :
    IsIntegral ℤ x :=
  IsIntegral.of_pow (by decide) (h ▸ isIntegral_of_mem_R_int hb)

private lemma redMod_zeta3 (p : ℕ) [NeZero p] (ip zp : ZMod p) (hi : ip ^ 2 + 1 = 0)
    (hz : zp ^ 2 + zp + 1 = 0) :
    redMod p ip zp hi hz ⟨zeta3, zeta3_mem_R_int⟩ = zp := by
  have h : (⟨zeta3, zeta3_mem_R_int⟩ : R_int) =
      ⟨(0 : ℤ) + (0 : ℤ) * I + (1 : ℤ) * zeta3 + (0 : ℤ) * (I * zeta3), span_int_mem_R_int 0 0 1 0⟩ := by
    ext; push_cast; ring
  rw [h, redMod_apply_span]; ring

private lemma redMod_one_sub_I (p : ℕ) [NeZero p] (ip zp : ZMod p) (hi : ip ^ 2 + 1 = 0)
    (hz : zp ^ 2 + zp + 1 = 0) :
    redMod p ip zp hi hz ⟨1 - I, one_sub_I_mem_R_int⟩ = 1 - ip := by
  have h : (⟨1 - I, one_sub_I_mem_R_int⟩ : R_int) =
      ⟨(1 : ℤ) + (-1 : ℤ) * I + (0 : ℤ) * zeta3 + (0 : ℤ) * (I * zeta3), span_int_mem_R_int 1 (-1) 0 0⟩ := by
    ext; push_cast; ring
  rw [h, redMod_apply_span]; ring

private lemma redMod_ofNat (p : ℕ) [NeZero p] (ip zp : ZMod p) (hi : ip ^ 2 + 1 = 0)
    (hz : zp ^ 2 + zp + 1 = 0) (n : ℕ) :
    redMod p ip zp hi hz ⟨(n : ℂ), natCast_mem R_int n⟩ = n := by
  have h : (⟨(n : ℂ), natCast_mem R_int n⟩ : R_int) =
      ⟨(n : ℤ) + (0 : ℤ) * I + (0 : ℤ) * zeta3 + (0 : ℤ) * (I * zeta3), span_int_mem_R_int n 0 0 0⟩ := by
    ext; push_cast; ring
  rw [h, redMod_apply_span]; simp

theorem not_cube_zeta3_K0 : ∀ c ∈ K0, c ^ 3 ≠ zeta3 := by
  intro c hc hcube
  have h6 : 6 * c ∈ R_int := six_mul_mem_R_int hc (isIntegral_of_pow_three zeta3_mem_R_int hcube)
  let φ := redMod 13 5 3 (by decide) (by decide)
  have hpow_R : (⟨6 * c, h6⟩ : R_int) ^ 3 = ⟨((216 : ℕ) : ℂ), natCast_mem R_int 216⟩ * ⟨zeta3, zeta3_mem_R_int⟩ := by
    ext; simp only [Subring.coe_pow, Subring.coe_mul]; push_cast; linear_combination 216 * hcube
  have hmap := congrArg φ hpow_R
  rw [map_pow, map_mul, redMod_ofNat, redMod_zeta3] at hmap
  have hdec : ∀ x : ZMod 13, x ^ 3 ≠ (216 : ZMod 13) * 3 := by decide
  exact hdec (φ ⟨6 * c, h6⟩) hmap

theorem not_cube_one_sub_I_mul_K0 (r : Fin 3) :
    ∀ c ∈ K0, c ^ 3 * zeta3 ^ (r : ℕ) ≠ 1 - I := by
  intro c hc heq
  have hmul : c ^ 3 = (1 - I) * zeta3 ^ ((3 - (r : ℕ)) % 3) := by
    have hzr : zeta3 ^ (r : ℕ) * zeta3 ^ ((3 - (r : ℕ)) % 3) = 1 := by
      fin_cases r <;> simp
      · rw [show zeta3 * zeta3 ^ 2 = zeta3 ^ 3 by ring, zeta3_cubed]
      · rw [show zeta3 ^ 2 * zeta3 = zeta3 ^ 3 by ring, zeta3_cubed]
    calc c ^ 3 = (c ^ 3 * zeta3 ^ (r : ℕ)) * zeta3 ^ ((3 - (r : ℕ)) % 3) := by
          rw [mul_assoc, hzr, mul_one]
      _ = (1 - I) * zeta3 ^ ((3 - (r : ℕ)) % 3) := by rw [heq]
  have hb_R : (1 - I) * zeta3 ^ ((3 - (r : ℕ)) % 3) ∈ R_int :=
    R_int.mul_mem one_sub_I_mem_R_int (R_int.pow_mem zeta3_mem_R_int _)
  have h6 : 6 * c ∈ R_int := six_mul_mem_R_int hc (isIntegral_of_pow_three hb_R hmul)
  let φ := redMod 37 31 26 (by decide) (by decide)
  have h_eq_R : (⟨6 * c, h6⟩ : R_int) ^ 3 * ⟨zeta3, zeta3_mem_R_int⟩ ^ (r : ℕ) =
      ⟨((216 : ℕ) : ℂ), natCast_mem R_int 216⟩ * ⟨1 - I, one_sub_I_mem_R_int⟩ := by
    ext; simp only [Subring.coe_mul, Subring.coe_pow]; push_cast; linear_combination 216 * heq
  have hmap := congrArg φ h_eq_R
  rw [map_mul, map_pow, map_pow, map_mul, redMod_zeta3, redMod_ofNat, redMod_one_sub_I] at hmap
  have hdec : ∀ (r : Fin 3) (x : ZMod 37), x ^ 3 * (26 : ZMod 37) ^ (r : ℕ) ≠ 216 * (1 - 31) := by
    decide
  exact hdec r (φ ⟨6 * c, h6⟩) hmap

private lemma zmod109_rhs_ne_zero (s : Fin 3) :
    (0 : ZMod 109) ≠ 216 * 18 * (1 - 76 : ZMod 109) ^ (3 - (s : ℕ)) := by
  fin_cases s <;> decide

private lemma zmod109_63_pow36 : (63 : ZMod 109) ^ 36 = 1 := by decide

private lemma zmod109_rhs_pow36_ne_one (s : Fin 3) :
    (1 : ZMod 109) ≠ (216 * 18 * (1 - 76 : ZMod 109) ^ (3 - (s : ℕ))) ^ 36 := by
  fin_cases s <;> decide

theorem not_cube_alphaI_mul_K0 (r s : Fin 3) :
    ∀ c ∈ K0, c ^ 3 * zeta3 ^ (r : ℕ) * (1 - I) ^ (s : ℕ) ≠ alphaI := by
  intro c hc heq
  let c' := c * (1 - I)
  have hc'K0 : c' ∈ K0 := K0.mul_mem hc (K0.sub_mem K0.one_mem I_mem_K0)
  have hzr : zeta3 ^ (r : ℕ) * zeta3 ^ ((3 - (r : ℕ)) % 3) = 1 := by
    fin_cases r <;> simp
    · rw [show zeta3 * zeta3 ^ 2 = zeta3 ^ 3 by ring, zeta3_cubed]
    · rw [show zeta3 ^ 2 * zeta3 = zeta3 ^ 3 by ring, zeta3_cubed]
  have hs3 : (s : ℕ) + (3 - (s : ℕ)) = 3 := by omega
  have hc'3 : c' ^ 3 = alphaI * zeta3 ^ ((3 - (r : ℕ)) % 3) * (1 - I) ^ (3 - (s : ℕ)) := by
    calc c' ^ 3 = c ^ 3 * (1 - I) ^ ((s : ℕ) + (3 - (s : ℕ))) := by dsimp [c']; rw [hs3]; ring
      _ = (c ^ 3 * (1 - I) ^ (s : ℕ)) * (1 - I) ^ (3 - (s : ℕ)) := by rw [pow_add]; ring
      _ = (c ^ 3 * zeta3 ^ (r : ℕ) * (1 - I) ^ (s : ℕ)) * zeta3 ^ ((3 - (r : ℕ)) % 3) * (1 - I) ^ (3 - (s : ℕ)) := by
          linear_combination -c ^ 3 * (1 - I) ^ (s : ℕ) * (1 - I) ^ (3 - (s : ℕ)) * hzr
      _ = alphaI * zeta3 ^ ((3 - (r : ℕ)) % 3) * (1 - I) ^ (3 - (s : ℕ)) := by rw [heq]
  have hb_R : alphaI * zeta3 ^ ((3 - (r : ℕ)) % 3) * (1 - I) ^ (3 - (s : ℕ)) ∈ R_int :=
    R_int.mul_mem (R_int.mul_mem alphaI_mem_R_int (R_int.pow_mem zeta3_mem_R_int _))
      (R_int.pow_mem one_sub_I_mem_R_int _)
  have h6 : 6 * c' ∈ R_int := six_mul_mem_R_int hc'K0 (isIntegral_of_pow_three hb_R hc'3)
  let φ := redMod 109 76 63 (by decide) (by decide)
  have h_eq_R : (⟨6 * c', h6⟩ : R_int) ^ 3 * ⟨zeta3, zeta3_mem_R_int⟩ ^ (r : ℕ) =
      ⟨((216 : ℕ) : ℂ), natCast_mem R_int 216⟩ * ⟨alphaI, alphaI_mem_R_int⟩ *
        ⟨1 - I, one_sub_I_mem_R_int⟩ ^ (3 - (s : ℕ)) := by
    ext
    simp only [Subring.coe_mul, Subring.coe_pow]
    push_cast
    have hpows : (1 - I) ^ (s : ℕ) * (1 - I) ^ (3 - (s : ℕ)) = (1 - I) ^ 3 := by
      rw [← pow_add, hs3]
    calc (6 * (c * (1 - I))) ^ 3 * zeta3 ^ (r : ℕ)
        = 216 * (c ^ 3 * zeta3 ^ (r : ℕ) * (1 - I) ^ 3) := by ring
      _ = 216 * (c ^ 3 * zeta3 ^ (r : ℕ) * ((1 - I) ^ (s : ℕ) * (1 - I) ^ (3 - (s : ℕ)))) := by
          rw [hpows]
      _ = 216 * (c ^ 3 * zeta3 ^ (r : ℕ) * (1 - I) ^ (s : ℕ)) * (1 - I) ^ (3 - (s : ℕ)) := by ring
      _ = 216 * alphaI * (1 - I) ^ (3 - (s : ℕ)) := by rw [heq]
  have hmap := congrArg φ h_eq_R
  rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, redMod_zeta3, redMod_ofNat, redMod_one_sub_I] at hmap
  have hα_val : φ ⟨alphaI, alphaI_mem_R_int⟩ = (18 : ZMod 109) := by
    have hα_eq : (⟨alphaI, alphaI_mem_R_int⟩ : R_int) =
        -(⟨((2 : ℕ) : ℂ), natCast_mem R_int 2⟩ + ⟨I, I_mem_R_int⟩ * (⟨zeta3, zeta3_mem_R_int⟩ - ⟨zeta3, zeta3_mem_R_int⟩ ^ 2)) *
          ⟨zeta3, zeta3_mem_R_int⟩ := by
      ext; push_cast; exact alphaI_eq_unit
    have hI_val : φ ⟨I, I_mem_R_int⟩ = (76 : ZMod 109) := by
      have : (⟨I, I_mem_R_int⟩ : R_int) =
          ⟨(0 : ℤ) + (1 : ℤ) * I + (0 : ℤ) * zeta3 + (0 : ℤ) * (I * zeta3), span_int_mem_R_int 0 1 0 0⟩ := by
        ext; push_cast; ring
      rw [this, redMod_apply_span]; ring
    rw [hα_eq, map_mul, map_neg, map_add, map_mul, map_sub, map_pow, redMod_ofNat, hI_val, redMod_zeta3]
    decide
  rw [hα_val] at hmap
  have hfact : Fact (Nat.Prime 109) := ⟨by decide⟩
  let x := φ ⟨6 * c', h6⟩
  by_cases hx0 : x = 0
  · have hzero : (0 : ZMod 109) = 216 * 18 * (1 - 76 : ZMod 109) ^ (3 - (s : ℕ)) := by
      simpa [x, hx0] using hmap
    exact zmod109_rhs_ne_zero s hzero
  · have h36 := congrArg (· ^ 36) hmap
    have hlhs : (x ^ 3 * (63 : ZMod 109) ^ (r : ℕ)) ^ 36 = 1 := by
      rw [mul_pow, ← pow_mul, show 3 * 36 = 109 - 1 by decide,
        @ZMod.pow_card_sub_one_eq_one 109 hfact x hx0, one_mul, ← pow_mul, mul_comm (r : ℕ) 36,
        pow_mul, zmod109_63_pow36, one_pow]
    change (x ^ 3 * (63 : ZMod 109) ^ (r : ℕ)) ^ 36 =
        (216 * 18 * (1 - 76 : ZMod 109) ^ (3 - (s : ℕ))) ^ 36 at h36
    rw [hlhs] at h36
    exact zmod109_rhs_pow36_ne_one s h36

/-! ## Two-stage Kummer tower and construction of `σ : Gal(ℂ/ℚ)` -/

private lemma exp_two_pi_I_div_three :
    Complex.exp (2 * Real.pi * I / 3) = zeta3 := by
  have h1 : (2 * Real.pi * I / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * I := by push_cast; ring
  rw [h1, Complex.exp_mul_I]
  have hc : Complex.cos ((2 * Real.pi / 3 : ℝ) : ℂ) = (-1 / 2 : ℂ) := by
    rw [← Complex.ofReal_cos]
    have h : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
      ring
    rw [h]; push_cast; ring
  have hs : Complex.sin ((2 * Real.pi / 3 : ℝ) : ℂ) = ((Real.sqrt 3 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sin]
    have h : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
    rw [h]
  rw [hc, hs]
  unfold zeta3; push_cast; ring

private def adjoinTower (K₀ : IntermediateField ℚ ℂ) (α : ℕ → ℂ) : ℕ → IntermediateField ℚ ℂ
  | 0 => K₀
  | k + 1 => ((adjoinTower K₀ α k)⟮α (k + 1)⟯).restrictScalars ℚ

/-- `exists_catalan_gal`: Galois automorphism fixing `K0`, `μ_{3^∞}`, and `(1 - I)^{1/3^∞}`,
while moving every cube root of `alphaI`. -/
theorem exists_catalan_gal :
    ∃ σ : Gal(ℂ/ℚ),
      (∀ x ∈ K0, σ x = x) ∧
      (∀ n : ℕ, ∀ ζ : ℂ, ζ ^ (3 ^ n) = 1 → σ ζ = ζ) ∧
      (∀ n : ℕ, ∀ r : ℂ, r ^ (3 ^ n) = 1 - I → σ r = r) ∧
      (∀ w : ℂ, w ^ 3 = alphaI → σ w ≠ w) := by
  let α : ℕ → ℂ := fun k => Complex.exp (2 * Real.pi * I / ((3 ^ (k + 1) : ℕ) : ℂ))
  have hα0 : α 0 = zeta3 := by
    dsimp [α]; simpa using exp_two_pi_I_div_three
  have hα_step : ∀ k, α (k + 1) ^ 3 = α k := by
    intro k
    dsimp [α]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    rw [pow_succ']
    have h3 : (3 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    field_simp [h3]
  let F : ℕ → IntermediateField ℚ ℂ := adjoinTower K0 α
  have hF0 : F 0 = K0 := rfl
  have hF_step : ∀ k, F (k + 1) = ((F k)⟮α (k + 1)⟯).restrictScalars ℚ := fun _ => rfl
  have hno_α0 : ∀ c ∈ F 0, c ^ 3 ≠ α 0 := by rw [hF0, hα0]; exact not_cube_zeta3_K0
  have hζ_F0 : zeta3 ∈ F 0 := zeta3_mem_K0
  have hα0_F0 : α 0 ∈ F 0 := by rw [hF0, hα0]; exact zeta3_mem_K0
  obtain ⟨_, hdesc1⟩ := norm_cube_tower F α hζ_F0 hα0_F0
    (by rw [hα0]; intro h; have h3 := zeta3_cubed; rw [h] at h3; norm_num at h3)
    hno_α0 hα_step hF_step
  let Finf : IntermediateField ℚ ℂ := ⨆ k, F k
  have hF_le_Finf : ∀ k, F k ≤ Finf := fun k => le_iSup F k
  have hmonoF : Monotone F := by
    intro a b hab
    induction b with
    | zero => rw [Nat.le_zero.mp hab]
    | succ m ih =>
      rcases Nat.eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact (ih (Nat.lt_succ_iff.mp hlt)).trans
          (fun x hx => mem_adjoin_simple_of_mem hx)
  have hmem_Finf : ∀ x ∈ Finf, ∃ k, x ∈ F k := by
    intro x hx
    rw [← SetLike.mem_coe, IntermediateField.coe_iSup_of_directed hmonoF.directed_le] at hx
    simpa using hx
  have h1mI_Finf : (1 - I) ∈ Finf := hF_le_Finf 0 (K0.sub_mem K0.one_mem I_mem_K0)
  have h1mI_ne : (1 - I : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this
  have hno_1mI : ∀ c ∈ Finf, c ^ 3 ≠ 1 - I := by
    intro c hc hcube
    obtain ⟨k, hck⟩ := hmem_Finf c hc
    obtain ⟨r, d, hd0, hbd⟩ := hdesc1 k (K0.sub_mem K0.one_mem I_mem_K0) h1mI_ne c hck hcube
    rw [hF0] at hd0
    rw [hα0] at hbd
    exact not_cube_one_sub_I_mul_K0 r d hd0 hbd.symm
  have hex_root : ∀ a : ℂ, ∃ b : ℂ, b ^ 3 = a := fun a => by
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_root (X ^ 3 - C a : ℂ[X]) (by
      have : (X ^ 3 - C a : ℂ[X]).degree = 3 := by compute_degree!
      rw [this]; decide)
    exact ⟨b, by simpa [IsRoot.def, sub_eq_zero] using hb⟩
  let β : ℕ → ℂ := fun k => Nat.recOn k (1 - I) (fun _ b => (hex_root b).choose)
  have hβ0 : β 0 = 1 - I := rfl
  have hβ_step : ∀ k, β (k + 1) ^ 3 = β k := fun k => (hex_root (β k)).choose_spec
  let G : ℕ → IntermediateField ℚ ℂ := adjoinTower Finf β
  have hG0 : G 0 = Finf := rfl
  have hG_step : ∀ k, G (k + 1) = ((G k)⟮β (k + 1)⟯).restrictScalars ℚ := fun _ => rfl
  obtain ⟨_, hdesc2⟩ := norm_cube_tower G β (hF_le_Finf 0 zeta3_mem_K0)
    h1mI_Finf h1mI_ne hno_1mI hβ_step hG_step
  let Minf : IntermediateField ℚ ℂ := ⨆ k, G k
  have hG_le_Minf : ∀ k, G k ≤ Minf := fun k => le_iSup G k
  have hmonoG : Monotone G := by
    intro a b hab
    induction b with
    | zero => rw [Nat.le_zero.mp hab]
    | succ m ih =>
      rcases Nat.eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact (ih (Nat.lt_succ_iff.mp hlt)).trans
          (fun x hx => mem_adjoin_simple_of_mem hx)
  have hmem_Minf : ∀ x ∈ Minf, ∃ k, x ∈ G k := by
    intro x hx
    rw [← SetLike.mem_coe, IntermediateField.coe_iSup_of_directed hmonoG.directed_le] at hx
    simpa using hx
  have hno_alphaI_Minf : ∀ w ∈ Minf, w ^ 3 ≠ alphaI := by
    intro w hw hcube
    obtain ⟨k, hwk⟩ := hmem_Minf w hw
    have hα_G0 : alphaI ∈ G 0 := hF_le_Finf 0 alphaI_mem_K0
    obtain ⟨s, c, hcFinf, hcs⟩ := hdesc2 k hα_G0 alphaI_ne_zero w hwk hcube
    rw [hG0] at hcFinf
    rw [hβ0] at hcs
    obtain ⟨m, hcm⟩ := hmem_Finf c hcFinf
    have hpow_ne : (1 - I) ^ (s : ℕ) ≠ 0 := pow_ne_zero _ h1mI_ne
    have hbK0 : alphaI / (1 - I) ^ (s : ℕ) ∈ F 0 := by
      rw [hF0]
      exact K0.div_mem alphaI_mem_K0 (K0.pow_mem (K0.sub_mem K0.one_mem I_mem_K0) (s : ℕ))
    have hbne : alphaI / (1 - I) ^ (s : ℕ) ≠ 0 := div_ne_zero alphaI_ne_zero hpow_ne
    have hc3 : c ^ 3 = alphaI / (1 - I) ^ (s : ℕ) := by
      rw [eq_div_iff hpow_ne, ← hcs]
    obtain ⟨r, d, hd0, hbd⟩ := hdesc1 m hbK0 hbne c hcm hc3
    rw [hF0] at hd0
    rw [hα0] at hbd
    have hcontra : d ^ 3 * zeta3 ^ (r : ℕ) * (1 - I) ^ (s : ℕ) = alphaI := by
      have hbd' := hbd.symm
      rw [eq_div_iff hpow_ne] at hbd'
      exact hbd'
    exact not_cube_alphaI_mul_K0 r s d hd0 hcontra
  have hζ_pow_mem : ∀ n : ℕ, ∀ ζ : ℂ, ζ ^ (3 ^ n) = 1 → ζ ∈ Finf := by
    intro n ζ hζn
    by_cases hn0 : n = 0
    · subst hn0; simp only [pow_zero, pow_one] at hζn; rw [hζn]; exact Finf.one_mem
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      have hαk_mem : α k ∈ F k := by
        cases k with
        | zero => exact hα0 ▸ zeta3_mem_K0
        | succ m => exact IntermediateField.mem_adjoin_simple_self (F m) (α (m + 1))
      have hαk_pow : α k ^ (3 ^ (k + 1)) = 1 := by
        dsimp [α]; rw [← Complex.exp_nat_mul]
        have hnz : ((3 ^ (k + 1) : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos (by decide : 0 < 3) _).ne'
        rw [mul_div_cancel₀ _ hnz, Complex.exp_two_pi_mul_I]
      have hinj : Set.InjOn (fun m : ℕ => α k ^ m) (Finset.range (3 ^ (k + 1))) := by
        have hle_case : ∀ a b : ℕ, a < 3 ^ (k + 1) → b < 3 ^ (k + 1) → a ≤ b →
            α k ^ a = α k ^ b → a = b := by
          intro a b ha hb hle heq
          dsimp [α] at heq
          rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, Complex.exp_eq_exp_iff_exists_int] at heq
          obtain ⟨j, hj⟩ := heq
          have h2piI : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
          have hN : ((3 ^ (k + 1) : ℕ) : ℂ) ≠ 0 := by
            exact_mod_cast (pow_pos (by decide : 0 < 3) (k + 1)).ne'
          have hratio : ((a : ℂ) - b) / ((3 ^ (k + 1) : ℕ) : ℂ) = j := by
            apply mul_right_cancel₀ h2piI
            linear_combination hj
          have hintC : ((a : ℤ) - b : ℂ) = ((j * (3 ^ (k + 1) : ℕ) : ℤ) : ℂ) := by
            calc ((a : ℤ) - b : ℂ) = (a : ℂ) - b := by push_cast; ring
              _ = (((a : ℂ) - b) / ((3 ^ (k + 1) : ℕ) : ℂ)) * ((3 ^ (k + 1) : ℕ) : ℂ) := by
                  rw [div_mul_cancel₀ _ hN]
              _ = ((j * (3 ^ (k + 1) : ℕ) : ℤ) : ℂ) := by rw [hratio]; push_cast; ring
          have hintZ : (a : ℤ) - b = j * (3 ^ (k + 1) : ℕ) := by exact_mod_cast hintC
          let N : ℤ := (3 ^ (k + 1) : ℕ)
          have hN_eq : N = (3 ^ (k + 1) : ℕ) := rfl
          have h1 : (b : ℤ) - a = (3 ^ (k + 1) : ℕ) * (-j) := by linear_combination -hintZ
          have hdvd : N ∣ (b : ℤ) - a := ⟨-j, h1⟩
          have hlt : (b : ℤ) - a < N := by change (b : ℤ) - a < (3 ^ (k + 1) : ℕ); omega
          have hge : 0 ≤ (b : ℤ) - a := by omega
          have hzero : (b : ℤ) - a = 0 := by
            by_contra hnz
            have hpos : 0 < (b : ℤ) - a := lt_of_le_of_ne hge (Ne.symm hnz)
            exact absurd (Int.le_of_dvd hpos hdvd) (not_le_of_gt hlt)
          omega
        intro m₁ hm₁ m₂ hm₂ heq
        rw [Finset.coe_range, Set.mem_Iio] at hm₁ hm₂
        rcases le_or_gt m₁ m₂ with hle | hlt
        · exact hle_case m₁ m₂ hm₁ hm₂ hle heq
        · exact (hle_case m₂ m₁ hm₂ hm₁ hlt.le heq.symm).symm
      let S : Finset ℂ := (Finset.range (3 ^ (k + 1))).image (fun m => α k ^ m)
      have hScard : S.card = 3 ^ (k + 1) := by
        rw [Finset.card_image_of_injOn hinj, Finset.card_range]
      let P : ℂ[X] := X ^ (3 ^ (k + 1)) - 1
      have hPne : P ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (pow_pos (by decide) _) 1
      have hSub : S ⊆ P.roots.toFinset := by
        intro z hz
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, IsRoot.def]
        obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hz
        simp only [P, eval_sub, eval_pow, eval_X, eval_one]
        rw [← pow_mul, mul_comm m _, pow_mul, hαk_pow, one_pow, sub_self]
      have hcard_le : P.roots.toFinset.card ≤ 3 ^ (k + 1) := by
        calc P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
          _ ≤ P.natDegree := Polynomial.card_roots' P
          _ ≤ 3 ^ (k + 1) := by dsimp [P]; compute_degree!
      have hEq : S = P.roots.toFinset := Finset.eq_of_subset_of_card_le hSub (by omega)
      have hζ_mem : ζ ∈ S := by
        rw [hEq, Multiset.mem_toFinset, Polynomial.mem_roots hPne, IsRoot.def]
        simp [P, hζn]
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hζ_mem
      exact hF_le_Finf k ((F k).pow_mem hαk_mem m)
  have hr_pow_mem : ∀ n : ℕ, ∀ r : ℂ, r ^ (3 ^ n) = 1 - I → r ∈ Minf := by
    intro n r hrn
    have hβn_pow : β n ^ (3 ^ n) = 1 - I := by
      clear hrn
      induction n with
      | zero => simp [hβ0]
      | succ k ih => rw [pow_succ', pow_mul, hβ_step k, ih]
    have hβn_ne : β n ≠ 0 := by
      intro h0
      rw [h0, zero_pow (pow_ne_zero n (by decide))] at hβn_pow
      exact h1mI_ne hβn_pow.symm
    have hq_pow : (r / β n) ^ (3 ^ n) = 1 := by
      rw [div_pow, hrn, hβn_pow, div_self h1mI_ne]
    have hq_mem : r / β n ∈ Minf := hG_le_Minf 0 (hζ_pow_mem n _ hq_pow)
    have hβ_mem : β n ∈ Minf := by
      have hm : β n ∈ G n := by
        cases n with
        | zero => exact hβ0 ▸ (hG0 ▸ h1mI_Finf)
        | succ k => exact IntermediateField.mem_adjoin_simple_self (G k) (β (k + 1))
      exact hG_le_Minf n hm
    have heq : r = (r / β n) * β n := (div_mul_cancel₀ r hβn_ne).symm
    rw [heq]
    exact Minf.mul_mem hq_mem hβ_mem
  -- Show Minf ≤ qbar via algebraic tower
  have hstep_qbar : ∀ {K : IntermediateField ℚ ℂ}, K ≤ qbar → ∀ {a : ℂ}, a ∈ qbar →
      (K⟮a⟯).restrictScalars ℚ ≤ qbar := by
    intro K hK a ha x hx
    let SK : Subalgebra K ℂ := {
      carrier := (qbar : Set ℂ)
      mul_mem' := qbar.mul_mem
      add_mem' := qbar.add_mem
      zero_mem' := qbar.zero_mem
      algebraMap_mem' := fun ⟨c, hc⟩ => hK hc
    }
    let qbarK : IntermediateField K ℂ := {
      SK with
      inv_mem' := fun _ hz => qbar.inv_mem hz
    }
    have hle : K⟮a⟯ ≤ qbarK :=
      IntermediateField.adjoin_le_iff.mpr (by intro z hz; subst hz; exact ha)
    exact hle hx
  have hFinf_qbar : Finf ≤ qbar := by
    refine iSup_le fun k => ?_
    induction k with
    | zero => exact le_algebraicClosure ℚ ℂ K0
    | succ m ih =>
      refine hstep_qbar ih ?_
      have hα_pow : α (m + 1) ^ (3 ^ (m + 2)) = 1 := by
        dsimp [α]; rw [← Complex.exp_nat_mul]
        have hnz : ((3 ^ (m + 2) : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos (by decide : 0 < 3) _).ne'
        rw [mul_div_cancel₀ _ hnz, Complex.exp_two_pi_mul_I]
      exact IsIntegral.of_pow (pow_pos (by decide : 0 < 3) _) (by rw [hα_pow]; exact isIntegral_one)
  have hMinf_qbar : Minf ≤ qbar := by
    refine iSup_le fun k => ?_
    induction k with
    | zero => exact hFinf_qbar
    | succ m ih =>
      refine hstep_qbar ih ?_
      have hm : β m ∈ qbar := ih (by
        cases m with
        | zero => exact hβ0 ▸ h1mI_Finf
        | succ j => exact IntermediateField.mem_adjoin_simple_self (G j) (β (j + 1)))
      have hβ3 : IsIntegral ℚ (β (m + 1) ^ 3) := by rw [hβ_step m]; exact hm
      exact IsIntegral.of_pow (by decide) hβ3
  -- Build M_qbar ≤ qbar, adjoin w0 with w0^3 = alphaI, lift to Gal(qbar/M_qbar), then to Gal(ℂ/ℚ)
  let Mq : IntermediateField ℚ qbar := Minf.comap qbar.val
  have hK0_Minf : K0 ≤ Minf := hG_le_Minf 0 |>.trans' (hF_le_Finf 0)
  have hα_Minf : alphaI ∈ Minf := hK0_Minf alphaI_mem_K0
  have hζ_Minf : zeta3 ∈ Minf := hK0_Minf zeta3_mem_K0
  let αq : qbar := ⟨alphaI, hMinf_qbar hα_Minf⟩
  let ζq : qbar := ⟨zeta3, hMinf_qbar hζ_Minf⟩
  have hα_Mq : αq ∈ Mq := hα_Minf
  have hζ_Mq : ζq ∈ Mq := hζ_Minf
  obtain ⟨w0, hw0⟩ := IsAlgClosed.exists_root (X ^ 3 - C αq : qbar[X]) (by
    have : (X ^ 3 - C αq : qbar[X]).degree = 3 := by compute_degree!
    rw [this]; decide)
  have hw0_pow : w0 ^ 3 = αq := by
    simpa [IsRoot.def, sub_eq_zero] using hw0
  have hw0_C : (w0 : ℂ) ^ 3 = alphaI := congrArg Subtype.val hw0_pow
  have hno_Mq : ∀ c : Mq, c ^ 3 ≠ ⟨αq, hα_Mq⟩ := by
    intro ⟨c, hc⟩ heq
    exact hno_alphaI_Minf c.1 hc (congrArg (fun x : Mq => ((x : qbar) : ℂ)) heq)
  let fpoly : Mq[X] := X ^ 3 - C ⟨αq, hα_Mq⟩
  have hf_irr : Irreducible fpoly := irreducible_X_pow_three_sub hno_Mq
  have hmin : minpoly Mq w0 = fpoly := (minpoly.eq_of_irreducible_of_monic hf_irr
    (by simp [fpoly, hw0_pow]) (monic_X_pow_sub_C _ (by decide))).symm
  have hw0_int : IsIntegral Mq w0 := ⟨fpoly, monic_X_pow_sub_C _ (by decide), by simp [fpoly, hw0_pow]⟩
  let pb := IntermediateField.adjoin.powerBasis hw0_int
  let ζM : Mq⟮w0⟯ := algebraMap Mq Mq⟮w0⟯ ⟨ζq, hζ_Mq⟩
  have hζw0 : aeval (ζM * pb.gen) (minpoly Mq (pb.gen : Mq⟮w0⟯)) = 0 := by
    have hmin_pb : minpoly Mq (pb.gen : Mq⟮w0⟯) = fpoly := by
      refine (minpoly.eq_of_irreducible_of_monic hf_irr (Subtype.ext ?_)
        (monic_X_pow_sub_C _ (by decide))).symm
      simp only [fpoly, map_sub, map_pow, aeval_X, aeval_C, Subalgebra.coe_zero]
      change (pb.gen : qbar) ^ 3 - αq = 0
      rw [show (pb.gen : qbar) = w0 from rfl, hw0_pow, sub_self]
    rw [hmin_pb]
    apply Subtype.ext
    simp only [fpoly, map_sub, map_pow, aeval_X, aeval_C]
    have hζ3q : ζq ^ 3 = 1 := Subtype.ext zeta3_cubed
    change (ζq * w0) ^ 3 - αq = 0
    rw [mul_pow, hζ3q, one_mul, hw0_pow, sub_self]
  let τ0 : Mq⟮w0⟯ →ₐ[Mq] Mq⟮w0⟯ := pb.lift (ζM * pb.gen) hζw0
  have hτ0_cube : τ0.comp (τ0.comp τ0) = AlgHom.id Mq Mq⟮w0⟯ := by
    apply pb.algHom_ext
    simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq]
    have hgen : τ0 pb.gen = ζM * pb.gen := pb.lift_gen _ _
    rw [hgen, map_mul, hgen, AlgHom.commutes, map_mul, map_mul, hgen, AlgHom.commutes]
    apply Subtype.ext
    have hζ3q : ζq ^ 3 = 1 := Subtype.ext zeta3_cubed
    change ζq * (ζq * (ζq * w0)) = w0
    calc ζq * (ζq * (ζq * w0)) = ζq ^ 3 * w0 := by ring
      _ = w0 := by rw [hζ3q, one_mul]
  let e0 : Mq⟮w0⟯ ≃ₐ[Mq] Mq⟮w0⟯ := {
    τ0 with
    invFun := τ0.comp τ0
    left_inv := fun x => DFunLike.congr_fun hτ0_cube x
    right_inv := fun x => by
      change τ0 (τ0 (τ0 x)) = x
      exact DFunLike.congr_fun hτ0_cube x
  }
  have : Algebra.IsAlgebraic Mq qbar := by
    have : Algebra.IsAlgebraic ℚ qbar := inferInstance
    exact Algebra.IsAlgebraic.tower_top (K := ℚ) (L := Mq) (A := qbar)
  have : Normal Mq qbar := normal_iff.mpr fun x =>
    ⟨Algebra.IsIntegral.isIntegral x, IsAlgClosed.splits _⟩
  let τq : qbar ≃ₐ[Mq] qbar := e0.liftNormal qbar
  let τGQ : GQ := τq.restrictScalars ℚ
  obtain ⟨σ, hσ_res⟩ := galRes_surjective τGQ
  have hσ_fix_Minf : ∀ x ∈ Minf, σ x = x := by
    intro x hx
    have hxq : x ∈ qbar := hMinf_qbar hx
    have hxMq : (⟨x, hxq⟩ : qbar) ∈ Mq := hx
    have h1 := congrArg (fun g : GQ => (g ⟨x, hxq⟩ : ℂ)) hσ_res
    rw [coe_galRes] at h1
    change σ x = ((τq (algebraMap Mq qbar ⟨⟨x, hxq⟩, hxMq⟩) : qbar) : ℂ) at h1
    rw [τq.commutes] at h1
    exact h1
  refine ⟨σ, fun x hx => hσ_fix_Minf x (hK0_Minf hx),
    fun n ζ hζn => hσ_fix_Minf ζ (hG_le_Minf 0 (hζ_pow_mem n ζ hζn)),
    fun n r hrn => hσ_fix_Minf r (hr_pow_mem n r hrn), ?_⟩
  intro w hw hsw
  obtain ⟨r, hr⟩ := eq_zeta3_pow_of_pow_three_eq (hw.trans hw0_C.symm)
  have hw0_σ : σ (w0 : ℂ) = zeta3 * (w0 : ℂ) := by
    have h1 := congrArg (fun g : GQ => (g w0 : ℂ)) hσ_res
    rw [coe_galRes] at h1
    have h2 : τGQ w0 = (τq (algebraMap Mq⟮w0⟯ qbar ⟨w0, IntermediateField.mem_adjoin_simple_self Mq w0⟩)) := rfl
    rw [h1, h2, e0.liftNormal_commutes]
    have hgen : e0 ⟨w0, IntermediateField.mem_adjoin_simple_self Mq w0⟩ =
        ζM * pb.gen := pb.lift_gen _ hζw0
    simp [hgen, ζM, pb, ζq]
  have hw_ne0 : (w0 : ℂ) ≠ 0 := by
    intro h0; rw [h0] at hw0_C; simp at hw0_C; exact alphaI_ne_zero hw0_C.symm
  have hζr_fix : σ (zeta3 ^ (r : ℕ)) = zeta3 ^ (r : ℕ) := by
    rw [map_pow, hσ_fix_Minf zeta3 hζ_Minf]
  have hsw_val : σ w = zeta3 * w := by
    rw [hr, map_mul, hζr_fix, hw0_σ]; ring
  rw [hsw_val] at hsw
  have hzeta1 : zeta3 = 1 := by
    have hw_ne : w ≠ 0 := by
      rw [hr]
      exact mul_ne_zero (pow_ne_zero _ (by
        intro h; have h3 := zeta3_cubed; rw [h] at h3; norm_num at h3)) hw_ne0
    apply mul_right_cancel₀ hw_ne
    simpa [one_mul] using hsw
  exact zeta3_ne_one hzeta1

theorem sigma_fixes_two_roots (σ : Gal(ℂ/ℚ))
    (hK0 : ∀ x ∈ K0, σ x = x)
    (hμ : ∀ n : ℕ, ∀ ζ : ℂ, ζ ^ (3 ^ n) = 1 → σ ζ = ζ)
    (hr : ∀ n : ℕ, ∀ r : ℂ, r ^ (3 ^ n) = 1 - I → σ r = r) :
    ∀ n : ℕ, ∀ r : ℂ, r ^ (3 ^ n) = 2 → σ r = r := by
  intro n r hr2
  -- 2 = I * (1 - I)^2, and I = ((-1)^n * I)^(3^n) since I^3 = -I
  let iroot : ℂ := (-1 : ℂ) ^ n * I
  have hiroot_pow : iroot ^ (3 ^ n) = I := by
    clear hr2
    induction n with
    | zero => simp [iroot]
    | succ k ih =>
      rw [pow_succ', pow_mul]
      have hstep : ((-1 : ℂ) ^ (k + 1) * I) ^ 3 = (-1 : ℂ) ^ k * I := by
        have hi3 : I ^ 3 = -I := by rw [pow_succ', I_sq]; ring
        have hm1_3 : ((-1 : ℂ) ^ (k + 1)) ^ 3 = (-1 : ℂ) ^ (k + 1) := by
          rcases Nat.even_or_odd (k + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
          · rw [hm]; simp [pow_mul]
          · rw [hm]; simp [pow_add]; norm_num
        calc ((-1 : ℂ) ^ (k + 1) * I) ^ 3
            = ((-1 : ℂ) ^ (k + 1)) ^ 3 * I ^ 3 := by ring
          _ = (-1 : ℂ) ^ (k + 1) * (-I) := by rw [hm1_3, hi3]
          _ = (-1 : ℂ) ^ k * I := by rw [pow_succ']; ring
      dsimp [iroot] at ih ⊢
      rw [hstep, ih]
  let a0 : ℂ := r / iroot
  have ha0_pow : (a0 ^ (3 ^ n)) = (1 - I) ^ 2 := by
    rw [div_pow, hr2, hiroot_pow, two_eq_I_mul_one_sub_I_sq, mul_div_cancel_left₀ _ Complex.I_ne_zero]
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_root (X ^ (3 ^ n) - C (1 - I) : ℂ[X]) (by
    have hdeg : (X ^ (3 ^ n) - C (1 - I) : ℂ[X]).degree = (3 ^ n : ℕ) := by
      have : (3 ^ n : ℕ) ≠ 0 := pow_ne_zero n (by decide)
      compute_degree!
    rw [hdeg]
    exact_mod_cast (pow_pos (by decide : 0 < 3) n).ne')
  have hs_pow : s ^ (3 ^ n) = 1 - I := by simpa [IsRoot.def, sub_eq_zero] using hs
  have hs_ne : s ≠ 0 := by
    intro h0; rw [h0, zero_pow (pow_ne_zero n (by decide))] at hs_pow
    have := congrArg Complex.im hs_pow; simp at this
  let ζ : ℂ := a0 / s ^ 2
  have hζ_pow : ζ ^ (3 ^ n) = 1 := by
    dsimp [ζ]
    rw [div_pow, ha0_pow, ← pow_mul, mul_comm 2 _, pow_mul, hs_pow, div_self]
    exact pow_ne_zero 2 (by intro h; have := congrArg Complex.im h; simp at this)
  have hσi : σ iroot = iroot := hK0 iroot (K0.mul_mem (K0.pow_mem (K0.neg_mem K0.one_mem) n) I_mem_K0)
  have hσs : σ s = s := hr n s hs_pow
  have hσζ : σ ζ = ζ := hμ n ζ hζ_pow
  have hr_eq : r = iroot * (ζ * s ^ 2) := by
    have hsi : iroot ≠ 0 := by
      intro h0; rw [h0, zero_pow (pow_ne_zero n (by decide))] at hiroot_pow
      exact Complex.I_ne_zero hiroot_pow.symm
    change r = iroot * ((r / iroot / s ^ 2) * s ^ 2)
    field_simp [hsi, hs_ne]
  have h1 : σ (iroot * (ζ * s ^ 2)) = σ iroot * σ (ζ * s ^ 2) := map_mul σ iroot (ζ * s ^ 2)
  have h2 : σ (ζ * s ^ 2) = σ ζ * (σ s) ^ 2 :=
    (map_mul σ ζ (s ^ 2)).trans (congrArg (σ ζ * ·) (map_pow σ s 2))
  calc σ r = σ (iroot * (ζ * s ^ 2)) := congrArg σ hr_eq
    _ = σ iroot * (σ ζ * (σ s) ^ 2) := by rw [h1, h2]
    _ = iroot * (ζ * s ^ 2) := by rw [hσi, hσζ, hσs]
    _ = r := hr_eq.symm

end OAI.NumberTheory.Transcendence.Catalan
