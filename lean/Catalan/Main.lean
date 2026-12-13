module

public import OAI.NumberTheory.Transcendence.Catalan.HeisenbergCover
public import OAI.NumberTheory.Transcendence.Proofs.ZetaAndExponentials
public import OAI.NumberTheory.Transcendence.Proofs.HoffmanBasis
public import OAI.NumberTheory.Transcendence.MixedTate.NumericalPeriods
public import OAI.NumberTheory.Transcendence.Arith.Local.StdEmb
public import OAI.NumberTheory.Transcendence.Fields.Core
import Mathlib.Algebra.MvPolynomial.Equiv

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Catalan

open Complex IntermediateField Curves Analytic Series Matrix MvPolynomial

attribute [local instance] Curves.analyticCurve

local instance instCurveTopoMain : CurveTopo := CurveTopo.assembled
local instance instPerfectMain : Curves.Perfect := Perfect.assembled
local instance instFreeLineMain : FreeLine := FreeLine.assembled
local instance instProGaloisMain : ProGalois := ProGalois.assembled

/-- The Catalan path frame of weight ≤ 2 on `line = ℙ¹ \ {-1, 1}` with basepoints `-1` and `i`. -/
def F : PathFrame K0 (Cover.unit line) Bool :=
  ⟨xPt, yPt, bBasis, poleDlog poles, poleDlog_basis poles ιK0⟩

/-- The weight-2 drive vertex for Catalan's constant. -/
abbrev V : Drive.Vertex K0 (Word Bool 2) :=
  F.vertex 2

theorem hReady : V.Ready False :=
  CoverReadyQual.assembled.ready dense_K0 (Cover.unit line) F 2

theorem hCont : Continuous V.gal :=
  bBasis.continuous_gal 2 xPt yPt

def wFalse : Word Bool 2 := ⟨[false], by decide⟩
def wTrue : Word Bool 2 := ⟨[true], by decide⟩
def wFT : Word Bool 2 := ⟨[false, true], by decide⟩
def wTF : Word Bool 2 := ⟨[true, false], by decide⟩

lemma wFalse_ne_wFT : wFalse ≠ wFT := by decide
lemma wFalse_ne_wTF : wFalse ≠ wTF := by decide
lemma wTrue_ne_wFT : wTrue ≠ wFT := by decide
lemma wTrue_ne_wTF : wTrue ≠ wTF := by decide
lemma wFT_ne_wTF : wFT ≠ wTF := by decide

def v0_K0 : Word Bool 2 → K0 :=
  (bBasis.betti K0 2 gammaPath).coeff

def v0 : Word Bool 2 → ℂ :=
  (bBasis.betti ℂ 2 gammaPath).coeff

lemma v0_eq_map : v0 = ιK0 ∘ v0_K0 := by
  funext w
  have h := congrArg (fun s : TWords ℂ Bool 2 => s w.val) (bBasis.map_betti ιK0 (n := 2) gammaPath)
  simp only [v0, v0_K0, Function.comp_apply, Series.coeff_eq]
  rw [← h, Series.map_apply]

abbrev e3 : ℤ_[3] →+* ℂ :=
  Arith.Local.stdEmbInt 3

lemma v0_eq_proBetti : v0 = e3 ∘ (bBasis.proBetti ℤ_[3] 2 (.of gammaPath)).coeff := by
  funext w
  rw [PathBasis.proBetti_of]
  have h := congrArg (fun s : TWords ℂ Bool 2 => s w.val) (bBasis.map_betti e3 (n := 2) gammaPath)
  simp only [v0, Function.comp_apply, Series.coeff_eq]
  rw [← h, Series.map_apply]

lemma V_P_mulVec_v0 :
    V.P.val *ᵥ v0 = (regularHolonomy (poleDlog poles) (.fin 2) gammaPath).coeff := by
  rw [PathFrame.vertex_P]
  change (bBasis.compGL (poleDlog poles) 2 xc yc).val *ᵥ (bBasis.betti ℂ 2 gammaPath).coeff = _
  exact bBasis.compGL_betti (poleDlog_basis poles ιK0) 2 gammaPath

lemma regularHolonomy_gammaPath_apply {l : List Bool} (hl : l.length ≤ 2) :
    (regularHolonomy (poleDlog poles) (.fin 2) gammaPath) l =
      iteratedIntegral (.mk gammaDom) (l.map (poleForm pℂ)) := by
  have hp : poleMap poles ιK0 = pℂ := by
    ext i; cases i <;> simp [poleMap, poles_false, poles_true, pℂ]
  have hmap := congrArg (fun s : TWords ℂ Bool 2 => s l)
    (poleHolonomy_map poles gammaPath (.fin 2))
  rw [← hmap, gammaPath_map_poleEquiv]
  unfold poleHolonomy
  have h1 :
      (holonomy (Bound.fin 2) (poleForm (poleMap poles ιK0))
        ((Path.Homotopic.Quotient.mk gammaDom).cast poleEquiv_xc poleEquiv_yc)) l =
      iteratedIntegral
        ((Path.Homotopic.Quotient.mk gammaDom).cast poleEquiv_xc poleEquiv_yc)
        (l.map (poleForm (poleMap poles ιK0))) :=
    holonomy_apply (poleForm (poleMap poles ιK0)) _ (by simpa using hl)
  have h2 :
      iteratedIntegral
        ((Path.Homotopic.Quotient.mk gammaDom).cast poleEquiv_xc poleEquiv_yc)
        (l.map (poleForm pℂ)) =
      iteratedIntegral (.mk gammaDom) (l.map (poleForm pℂ)) :=
    iteratedIntegral_cast (.mk gammaDom) poleEquiv_xc poleEquiv_yc _
  have h12 :
      iteratedIntegral
        ((Path.Homotopic.Quotient.mk gammaDom).cast poleEquiv_xc poleEquiv_yc)
        (l.map (poleForm (poleMap poles ιK0))) =
      iteratedIntegral
        ((Path.Homotopic.Quotient.mk gammaDom).cast poleEquiv_xc poleEquiv_yc)
        (l.map (poleForm pℂ)) := by
    have haux : ∀ (p1 p2 : Bool ↪ ℂ), p1 = p2 →
        ∀ (a b : poleDomain p1) (a' b' : poleDomain p2),
          a.1 = a'.1 → b.1 = b'.1 →
          ∀ (γ1 : πpath a b) (γ2 : πpath a' b'), HEq γ1 γ2 →
          iteratedIntegral γ1 (l.map (poleForm p1)) =
            iteratedIntegral γ2 (l.map (poleForm p2)) := by
      rintro p1 _ rfl a b a' b' ha hb γ1 γ2 hγ
      obtain rfl : a = a' := Subtype.ext ha
      obtain rfl : b = b' := Subtype.ext hb
      obtain rfl : γ1 = γ2 := eq_of_heq hγ
      rfl
    exact haux (poleMap poles ιK0) pℂ hp _ _ _ _ rfl rfl _ _ HEq.rfl
  exact h1.trans (h12.trans h2)

lemma VP_v0_wFalse : (V.P.val *ᵥ v0) wFalse = -(Real.pi * I / 2) := by
  rw [V_P_mulVec_v0]
  change (regularHolonomy (poleDlog poles) (.fin 2) gammaPath) [false] = _
  rw [regularHolonomy_gammaPath_apply (by decide)]
  simpa using integral_w0

lemma VP_v0_wTrue : (V.P.val *ᵥ v0) wTrue = -((Real.log 2 / 2 : ℝ) : ℂ) - Real.pi * I / 4 := by
  rw [V_P_mulVec_v0]
  change (regularHolonomy (poleDlog poles) (.fin 2) gammaPath) [true] = _
  rw [regularHolonomy_gammaPath_apply (by decide)]
  simpa using integral_w1

lemma VP_v0_wFT :
    (V.P.val *ᵥ v0) wFT =
      -((Real.pi ^ 2 / 16 : ℝ) : ℂ) + (I * Real.pi / 2) * (Real.log 2 : ℂ) -
        I * (catalanConstant : ℂ) := by
  rw [V_P_mulVec_v0]
  change (regularHolonomy (poleDlog poles) (.fin 2) gammaPath) [false, true] = _
  rw [regularHolonomy_gammaPath_apply (by decide)]
  simpa using integral_w0_w1

def C_comm_C : TWords ℂ Bool 2 :=
  Series.W [false, true] - Series.W [true, false]

lemma C_comm_C_eq_map : C_comm_C = Series.map e3 C_comm := by
  ext l hl
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l'⟩⟩⟩
  · simp [C_comm_C, C_comm]
  · simp [C_comm_C, C_comm]
  · cases a <;> cases b <;> simp [C_comm_C, C_comm]
  · simp at hl

lemma mulVec_C_comm_eq (M : Matrix (Word Bool 2) (Word Bool 2) ℂ) (u : Word Bool 2) :
    (M *ᵥ C_comm_C.coeff) u = M u wFT - M u wTF := by
  rw [Matrix.mulVec, dotProduct]
  have hsupp : ∀ w : Word Bool 2, w ≠ wFT → w ≠ wTF → M u w * C_comm_C.coeff w = 0 := by
    intro w h1 h2
    have hcoeff : C_comm_C.coeff w = 0 := by
      rw [Series.coeff_eq]
      have hw1 : w.val ≠ [false, true] := fun he => h1 (by ext; simp [wFT, he])
      have hw2 : w.val ≠ [true, false] := fun he => h2 (by ext; simp [wTF, he])
      simp [C_comm_C, Series.sub_apply, Series.W_apply, hw1.symm, hw2.symm]
    rw [hcoeff, mul_zero]
  rw [Finset.sum_eq_add wFT wTF wFT_ne_wTF (fun w _ h => hsupp w h.1 h.2)]
  · have hFT : C_comm_C.coeff wFT = 1 := by
      rw [Series.coeff_eq]
      change (Series.W [false, true] - Series.W [true, false] : TWords ℂ Bool 2) [false, true] = 1
      simp [Series.sub_apply, Series.W_apply]
    have hTF : C_comm_C.coeff wTF = -1 := by
      rw [Series.coeff_eq]
      change (Series.W [false, true] - Series.W [true, false] : TWords ℂ Bool 2) [true, false] = -1
      simp [Series.sub_apply, Series.W_apply]
    rw [hFT, hTF, mul_one, mul_neg, mul_one, sub_eq_add_neg]
  · intro h; exact absurd (Finset.mem_univ wFT) h
  · intro h; exact absurd (Finset.mem_univ wTF) h

lemma VP_mulVec_C_comm_wFalse : (V.P.val *ᵥ C_comm_C.coeff) wFalse = 0 := by
  rw [mulVec_C_comm_eq, PathFrame.vertex_P]
  have h1 : (bBasis.compGL (poleDlog poles) 2 xc yc).val wFalse wFT = 0 :=
    bBasis.compGL_triangular (poleDlog_basis poles ιK0) 2 xc yc wFalse wFT (by decide)
  have h2 : (bBasis.compGL (poleDlog poles) 2 xc yc).val wFalse wTF = 0 :=
    bBasis.compGL_triangular (poleDlog_basis poles ιK0) 2 xc yc wFalse wTF (by decide)
  change (bBasis.compGL (poleDlog poles) 2 xc yc).val wFalse wFT -
      (bBasis.compGL (poleDlog poles) 2 xc yc).val wFalse wTF = 0
  rw [h1, h2, sub_zero]

lemma VP_mulVec_C_comm_wTrue : (V.P.val *ᵥ C_comm_C.coeff) wTrue = 0 := by
  rw [mulVec_C_comm_eq, PathFrame.vertex_P]
  have h1 : (bBasis.compGL (poleDlog poles) 2 xc yc).val wTrue wFT = 0 :=
    bBasis.compGL_triangular (poleDlog_basis poles ιK0) 2 xc yc wTrue wFT (by decide)
  have h2 : (bBasis.compGL (poleDlog poles) 2 xc yc).val wTrue wTF = 0 :=
    bBasis.compGL_triangular (poleDlog_basis poles ιK0) 2 xc yc wTrue wTF (by decide)
  change (bBasis.compGL (poleDlog poles) 2 xc yc).val wTrue wFT -
      (bBasis.compGL (poleDlog poles) 2 xc yc).val wTrue wTF = 0
  rw [h1, h2, sub_zero]

lemma VP_mulVec_C_comm_wFT :
    (V.P.val *ᵥ C_comm_C.coeff) wFT = -4 * (Real.pi : ℂ) ^ 2 := by
  rw [mulVec_C_comm_eq, PathFrame.vertex_P]
  have h1 : (bBasis.compGL (poleDlog poles) 2 xc yc).val wFT wFT = -4 * (Real.pi : ℂ) ^ 2 := by
    have hlead := bBasis.compGL_leading (poleDlog_basis poles ιK0) 2 xc yc wFT wFT (by decide)
    change (bBasis.compGL (poleDlog poles) 2 xc yc).val wFT wFT = _
    rw [hlead]
    change (List.zipWith (fun a b => bBasis.firstPeriod (poleDlog poles) xc a b)
        [false, true] [false, true]).prod = _
    simp only [List.zipWith_cons_cons, List.zipWith_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [bBasis_spec xc false false, bBasis_spec xc true true]
    simp only [ite_true, tatePeriod]
    ring_nf
    rw [Complex.I_sq]
    ring
  have h2 : (bBasis.compGL (poleDlog poles) 2 xc yc).val wFT wTF = 0 := by
    have hlead := bBasis.compGL_leading (poleDlog_basis poles ιK0) 2 xc yc wFT wTF (by decide)
    change (bBasis.compGL (poleDlog poles) 2 xc yc).val wFT wTF = _
    rw [hlead]
    change (List.zipWith (fun a b => bBasis.firstPeriod (poleDlog poles) xc a b)
        [false, true] [true, false]).prod = _
    simp only [List.zipWith_cons_cons, List.zipWith_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [bBasis_spec xc false true]
    simp
  change (bBasis.compGL (poleDlog poles) 2 xc yc).val wFT wFT -
      (bBasis.compGL (poleDlog poles) 2 xc yc).val wFT wTF = _
  rw [h1, h2, sub_zero]

noncomputable def Gk (k : ℕ) : GL (Word Bool 2) ℂ :=
  Matrix.GeneralLinearGroup.map (e3.comp (ZHat.proj p3)) (V.gal (σGK ^ k))

lemma Gk_mulVec_v0 (k : ℕ) :
    (Gk k).val *ᵥ v0 = v0 + ((k : ℂ) * e3 c_cocycle) • C_comm_C.coeff := by
  have hgal := bBasis.map_gal_proBetti 2 xPt yPt (ZHat.continuous_proj p3) (σGK ^ k) (.of gammaPath)
  have hpow := proBetti_galK_pow k
  let M : Matrix (Word Bool 2) (Word Bool 2) ℤ_[3] :=
    (Matrix.GeneralLinearGroup.map (ZHat.proj p3) (bBasis.gal 2 xPt yPt (σGK ^ k))).val
  have hgal' : M *ᵥ (bBasis.proBetti ℤ_[3] 2 (ProPath.of gammaPath)).coeff =
      (bBasis.proBetti ℤ_[3] 2 ((ProPath.galK xPt yPt (σGK ^ k)) (ProPath.of gammaPath))).coeff := hgal
  have hmap : (Gk k).val = M.map e3 := rfl
  funext w
  rw [hmap, v0_eq_proBetti]
  have hmul : (M.map e3 *ᵥ (e3 ∘ (bBasis.proBetti ℤ_[3] 2 (ProPath.of gammaPath)).coeff)) w =
      e3 ((M *ᵥ (bBasis.proBetti ℤ_[3] 2 (ProPath.of gammaPath)).coeff) w) := by
    simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
  rw [hmul, hgal', hpow]
  have hadd : ((bBasis.proBetti ℤ_[3] 2 (ProPath.of gammaPath) +
      ((k : ℤ_[3]) * c_cocycle) • C_comm).coeff w) =
      (bBasis.proBetti ℤ_[3] 2 (ProPath.of gammaPath)).coeff w +
      ((k : ℤ_[3]) * c_cocycle) * C_comm.coeff w := by
    simp only [Series.coeff_eq, Series.add_apply, Series.smul_apply, smul_eq_mul]
  rw [hadd]
  simp only [map_add, map_mul, map_natCast]
  have hcC : e3 (C_comm.coeff w) = C_comm_C.coeff w := by
    have hc := congrArg (fun s : TWords ℂ Bool 2 => s.coeff w) C_comm_C_eq_map
    simpa only [Series.coeff_eq, Series.map_apply] using hc.symm
  rw [hcC]
  simp only [Pi.add_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul]

lemma VP_Gk_mulVec_v0 (k : ℕ) :
    (V.P * Gk k).val *ᵥ v0 =
      V.P.val *ᵥ v0 + ((k : ℂ) * e3 c_cocycle) • (V.P.val *ᵥ C_comm_C.coeff) := by
  change (V.P.val * (Gk k).val) *ᵥ v0 = _
  rw [← Matrix.mulVec_mulVec, Gk_mulVec_v0 k, Matrix.mulVec_add, Matrix.mulVec_smul]

def linForm (u : Word Bool 2) : MvPolynomial (Word Bool 2 × Word Bool 2) K0 :=
  ∑ w : Word Bool 2, MvPolynomial.C (v0_K0 w) * MvPolynomial.X (u, w)

lemma aeval_linForm (M : Matrix (Word Bool 2) (Word Bool 2) ℂ) (u : Word Bool 2) :
    MvPolynomial.aeval (fun i => M i.1 i.2) (linForm u) = (M *ᵥ v0) u := by
  simp only [linForm, map_sum, map_mul, aeval_C, aeval_X, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [v0_eq_map]
  exact mul_comm _ _

def P_pi : MvPolynomial (Word Bool 2 × Word Bool 2) K0 :=
  MvPolynomial.C (2 * iK0) * linForm wFalse

def P_log2 : MvPolynomial (Word Bool 2 × Word Bool 2) K0 :=
  linForm wFalse - MvPolynomial.C 2 * linForm wTrue

def P_G : MvPolynomial (Word Bool 2 × Word Bool 2) K0 :=
  MvPolynomial.C iK0 *
    (linForm wFT + MvPolynomial.C (1 / 16 : K0) * P_pi ^ 2 -
      MvPolynomial.C (iK0 / 2) * P_pi * P_log2)

lemma aeval_P_pi_VP :
    MvPolynomial.aeval (fun i => V.P.val i.1 i.2) P_pi = (Real.pi : ℂ) := by
  simp only [P_pi, map_mul, aeval_C, aeval_linForm, VP_v0_wFalse]
  change 2 * I * (-(Real.pi * I / 2)) = (Real.pi : ℂ)
  calc 2 * I * (-(Real.pi * I / 2)) = -(Real.pi : ℂ) * I ^ 2 := by ring
    _ = (Real.pi : ℂ) := by rw [Complex.I_sq]; ring

lemma aeval_P_log2_VP :
    MvPolynomial.aeval (fun i => V.P.val i.1 i.2) P_log2 = (Real.log 2 : ℂ) := by
  simp only [P_log2, map_sub, map_mul, map_ofNat, aeval_linForm, VP_v0_wFalse, VP_v0_wTrue]
  push_cast
  ring

lemma aeval_P_G_VP :
    MvPolynomial.aeval (fun i => V.P.val i.1 i.2) P_G = (catalanConstant : ℂ) := by
  simp only [P_G, map_mul, map_add, map_sub, map_pow, aeval_C, aeval_P_pi_VP, aeval_P_log2_VP,
    aeval_linForm, VP_v0_wFT]
  have hi : algebraMap K0 ℂ iK0 = I := rfl
  have h16 : algebraMap K0 ℂ (1 / 16 : K0) = (1 / 16 : ℂ) := by
    simp only [map_div₀, map_one, map_ofNat]
  have hi2 : algebraMap K0 ℂ (iK0 / 2) = I / 2 := by
    rw [map_div₀, map_ofNat, hi]
  rw [hi, h16, hi2]
  calc I * (-((Real.pi ^ 2 / 16 : ℝ) : ℂ) + I * Real.pi / 2 * Real.log 2 - I * catalanConstant +
        1 / 16 * (Real.pi : ℂ) ^ 2 - I / 2 * (Real.pi : ℂ) * Real.log 2)
      = -I ^ 2 * (catalanConstant : ℂ) := by push_cast; ring
    _ = (catalanConstant : ℂ) := by rw [Complex.I_sq]; ring

def lam : ℂ :=
  -4 * I * e3 c_cocycle * (Real.pi : ℂ) ^ 2

lemma lam_ne_zero : lam ≠ 0 := by
  have hc : e3 c_cocycle ≠ 0 := by
    intro h
    exact c_cocycle_ne_zero (Arith.Local.stdEmbInt_injective 3 (h.trans (map_zero e3).symm))
  simp only [lam, ne_eq, mul_eq_zero, neg_eq_zero, OfNat.ofNat_ne_zero, Complex.I_ne_zero,
    false_or, pow_eq_zero_iff, OfNat.ofNat_ne_zero, not_false_eq_true, Complex.ofReal_eq_zero,
    Real.pi_ne_zero, or_false]
  exact hc

lemma aeval_P_pi_Gk (k : ℕ) :
    MvPolynomial.aeval (fun i => (V.P * Gk k).val i.1 i.2) P_pi = (Real.pi : ℂ) := by
  simp only [P_pi, map_mul, aeval_C, aeval_linForm, VP_Gk_mulVec_v0, Pi.add_apply, Pi.smul_apply,
    VP_mulVec_C_comm_wFalse, smul_zero, add_zero, VP_v0_wFalse]
  change 2 * I * (-(Real.pi * I / 2)) = (Real.pi : ℂ)
  calc 2 * I * (-(Real.pi * I / 2)) = -(Real.pi : ℂ) * I ^ 2 := by ring
    _ = (Real.pi : ℂ) := by rw [Complex.I_sq]; ring

lemma aeval_P_log2_Gk (k : ℕ) :
    MvPolynomial.aeval (fun i => (V.P * Gk k).val i.1 i.2) P_log2 = (Real.log 2 : ℂ) := by
  simp only [P_log2, map_sub, map_mul, map_ofNat, aeval_linForm, VP_Gk_mulVec_v0,
    Pi.add_apply, Pi.smul_apply, VP_mulVec_C_comm_wFalse, VP_mulVec_C_comm_wTrue, smul_zero,
    add_zero, VP_v0_wFalse, VP_v0_wTrue]
  push_cast
  ring

lemma aeval_P_G_Gk (k : ℕ) :
    MvPolynomial.aeval (fun i => (V.P * Gk k).val i.1 i.2) P_G =
      (catalanConstant : ℂ) + (k : ℂ) * lam := by
  simp only [P_G, map_mul, map_add, map_sub, map_pow, aeval_C, aeval_P_pi_Gk, aeval_P_log2_Gk,
    aeval_linForm, VP_Gk_mulVec_v0, Pi.add_apply, Pi.smul_apply, VP_mulVec_C_comm_wFT, smul_eq_mul,
    VP_v0_wFT]
  have hi : algebraMap K0 ℂ iK0 = I := rfl
  have h16 : algebraMap K0 ℂ (1 / 16 : K0) = (1 / 16 : ℂ) := by
    simp only [map_div₀, map_one, map_ofNat]
  have hi2 : algebraMap K0 ℂ (iK0 / 2) = I / 2 := by
    rw [map_div₀, map_ofNat, hi]
  rw [hi, h16, hi2]
  calc I * (-((Real.pi ^ 2 / 16 : ℝ) : ℂ) + I * Real.pi / 2 * Real.log 2 - I * catalanConstant +
        k * e3 c_cocycle * (-4 * (Real.pi : ℂ) ^ 2) +
        1 / 16 * (Real.pi : ℂ) ^ 2 - I / 2 * (Real.pi : ℂ) * Real.log 2)
      = -I ^ 2 * (catalanConstant : ℂ) + (k : ℂ) * (-4 * I * e3 c_cocycle * (Real.pi : ℂ) ^ 2) := by
          push_cast; ring
    _ = (catalanConstant : ℂ) + (k : ℂ) * lam := by
          rw [Complex.I_sq]; dsimp [lam]; ring

lemma K0_le_qbar : K0 ≤ algebraicClosure ℚ ℂ := by
  intro x hx
  let y : K0 := ⟨x, hx⟩
  have hy : IsAlgebraic ℚ y := Algebra.IsAlgebraic.isAlgebraic y
  have hxℂ : IsAlgebraic ℚ x := by
    rcases hy with ⟨p, hp0, hp⟩
    refine ⟨p, hp0, ?_⟩
    have h := congrArg (algebraMap K0 ℂ) hp
    have hxval : algebraMap K0 ℂ y = x := rfl
    rw [map_zero] at h
    rw [Polynomial.aeval_def]
    rw [show algebraMap ℚ ℂ = (algebraMap K0 ℂ).comp (algebraMap ℚ K0) from
      RingHom.ext fun q => by simp]
    rw [← hxval, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def]
    exact h
  rw [← IntermediateField.acl_bot, IntermediateField.mem_acl]
  exact hxℂ.tower_top _

lemma algebraicIndependent_K0_pi_log2 :
    AlgebraicIndependent K0 ![(Real.pi : ℂ), (Real.log 2 : ℂ)] := by
  let idx : Fin 2 → Option Nat.Primes := ![none, some ⟨2, Nat.prime_two⟩]
  have hinj : Function.Injective idx := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [idx] at h ⊢
  have hcomp := MixedTate.algebraicIndependent_pi_primeLogs.comp idx hinj
  have heq : ((fun i : Option Nat.Primes =>
      Option.elim i (Real.pi : ℂ) (fun p => ↑(Real.log (p.val : ℝ)))) ∘ idx) =
      ![(Real.pi : ℂ), (Real.log 2 : ℂ)] := by
    ext i
    fin_cases i
    · simp [idx]
    · simp [idx]
      congr 1
  rw [heq] at hcomp
  exact hcomp.mono_base K0_le_qbar

lemma algebraicIndependent_K0_catalan_pi_log2 :
    AlgebraicIndependent K0 ![(catalanConstant : ℂ), (Real.pi : ℂ), (Real.log 2 : ℂ)] := by
  rw [algebraicIndependent_iff_injective_aeval]
  intro F₁ F₂ hF
  apply sub_eq_zero.mp
  set F0 : MvPolynomial (Fin 3) K0 := F₁ - F₂
  have hF0 : MvPolynomial.aeval ![(catalanConstant : ℂ), (Real.pi : ℂ), (Real.log 2 : ℂ)] F0 = 0 := by
    simp only [F0, map_sub, hF, sub_self]
  let f : MvPolynomial (Word Bool 2 × Word Bool 2) K0 :=
    MvPolynomial.bind₁ ![P_G, P_pi, P_log2] F0
  have hf : MvPolynomial.aeval (fun i => V.P.val i.1 i.2) f = 0 := by
    dsimp [f]
    rw [MvPolynomial.aeval_bind₁]
    have hvec : (fun i : Fin 3 =>
        MvPolynomial.aeval (fun j => V.P.val j.1 j.2) (![P_G, P_pi, P_log2] i)) =
        ![(catalanConstant : ℂ), (Real.pi : ℂ), (Real.log 2 : ℂ)] := by
      ext i
      fin_cases i
      · exact aeval_P_G_VP
      · exact aeval_P_pi_VP
      · exact aeval_P_log2_VP
    rw [hvec]
    exact hF0
  have hqual (k : ℕ) :
      MvPolynomial.aeval ![(catalanConstant : ℂ) + (k : ℂ) * lam, (Real.pi : ℂ), (Real.log 2 : ℂ)] F0 = 0 := by
    have hk := LoopD.DQual.assembled V hReady hCont f hf p3 e3 (σGK ^ k)
    dsimp [f] at hk
    rw [MvPolynomial.aeval_bind₁] at hk
    have hvec : (fun i : Fin 3 =>
        MvPolynomial.aeval (fun j => (V.P * Gk k).val j.1 j.2) (![P_G, P_pi, P_log2] i)) =
        ![(catalanConstant : ℂ) + (k : ℂ) * lam, (Real.pi : ℂ), (Real.log 2 : ℂ)] := by
      ext i
      fin_cases i
      · exact aeval_P_G_Gk k
      · exact aeval_P_pi_Gk k
      · exact aeval_P_log2_Gk k
    change MvPolynomial.aeval (fun i => MvPolynomial.aeval
        (fun j => (V.P * Gk k).val j.1 j.2) (![P_G, P_pi, P_log2] i)) F0 = 0 at hk
    rwa [hvec] at hk
  let e := MvPolynomial.finSuccEquiv K0 2
  let ev12 : MvPolynomial (Fin 2) K0 →ₐ[K0] ℂ :=
    MvPolynomial.aeval ![(Real.pi : ℂ), (Real.log 2 : ℂ)]
  let q : Polynomial ℂ := (e F0).map ev12.toRingHom
  have hq_eval (t : ℂ) :
      q.eval t = MvPolynomial.aeval ![t, (Real.pi : ℂ), (Real.log 2 : ℂ)] F0 := by
    let Φ : MvPolynomial (Fin 3) K0 →ₐ[K0] ℂ :=
      ((Polynomial.aeval t).restrictScalars K0).comp
        ((Polynomial.mapAlgHom ev12).comp e.toAlgHom)
    have hΦ : Φ = MvPolynomial.aeval ![t, (Real.pi : ℂ), (Real.log 2 : ℂ)] := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp [Φ, e, MvPolynomial.finSuccEquiv_X_zero]
      · change Polynomial.aeval t (Polynomial.map ev12.toRingHom ((e (X (0 : Fin 2).succ)))) = _
        rw [MvPolynomial.finSuccEquiv_X_succ]
        simp [ev12]
      · change Polynomial.aeval t (Polynomial.map ev12.toRingHom ((e (X (1 : Fin 2).succ)))) = _
        rw [MvPolynomial.finSuccEquiv_X_succ]
        simp [ev12]
    exact DFunLike.congr_fun hΦ F0
  have hq_zero : q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hinj_r : Function.Injective (fun k : ℕ => (catalanConstant : ℂ) + (k : ℂ) * lam) := by
      intro a b h
      have h' : ((a : ℂ) - (b : ℂ)) * lam = 0 := by linear_combination h
      have hsub : (a : ℂ) = (b : ℂ) := sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_right lam_ne_zero)
      exact Nat.cast_injective hsub
    refine (Set.infinite_range_of_injective hinj_r).mono ?_
    rintro _ ⟨k, rfl⟩
    change q.eval ((catalanConstant : ℂ) + (k : ℂ) * lam) = 0
    rw [hq_eval]
    exact hqual k
  have he0 : e F0 = 0 := by
    apply Polynomial.ext
    intro n
    have hcn : ev12 ((e F0).coeff n) = 0 := by
      simpa [q, Polynomial.coeff_map] using congrArg (fun p : Polynomial ℂ => p.coeff n) hq_zero
    have hinj12 : Function.Injective ev12 :=
      algebraicIndependent_iff_injective_aeval.mp algebraicIndependent_K0_pi_log2
    exact hinj12 (hcn.trans (map_zero ev12).symm)
  exact e.injective (he0.trans (map_zero e).symm)

theorem algebraicIndependent_pi_log2_catalan :
    AlgebraicIndependent (algebraicClosure ℚ ℂ)
      ![(Real.pi : ℂ), (Real.log 2 : ℂ), (catalanConstant : ℂ)] := by
  let perm : Fin 3 → Fin 3 := ![1, 2, 0]
  have hinj : Function.Injective perm := by decide
  have hK0 : AlgebraicIndependent K0 ![(Real.pi : ℂ), (Real.log 2 : ℂ), (catalanConstant : ℂ)] := by
    have hc := algebraicIndependent_K0_catalan_pi_log2.comp perm hinj
    have heq : (![(catalanConstant : ℂ), (Real.pi : ℂ), (Real.log 2 : ℂ)] ∘ perm) =
        ![(Real.pi : ℂ), (Real.log 2 : ℂ), (catalanConstant : ℂ)] := by
      ext i; fin_cases i <;> rfl
    rwa [heq] at hc
  have hQ : AlgebraicIndependent ℚ ![(Real.pi : ℂ), (Real.log 2 : ℂ), (catalanConstant : ℂ)] :=
    hK0.restrictScalars (algebraMap ℚ K0).injective
  exact hQ.algebraicClosure

theorem algebraicIndependent_pi_catalan :
    AlgebraicIndependent (algebraicClosure ℚ ℂ)
      ![(Real.pi : ℂ), (catalanConstant : ℂ)] := by
  let f : Fin 2 → Fin 3 := ![0, 2]
  have hinj : Function.Injective f := by decide
  have hc := algebraicIndependent_pi_log2_catalan.comp f hinj
  have heq : (![(Real.pi : ℂ), (Real.log 2 : ℂ), (catalanConstant : ℂ)] ∘ f) =
      ![(Real.pi : ℂ), (catalanConstant : ℂ)] := by
    ext i; fin_cases i <;> rfl
  rwa [heq] at hc

theorem catalanConstant_transcendental :
    Transcendental ℚ catalanConstant := by
  have hQ : AlgebraicIndependent ℚ ![(Real.pi : ℂ), (Real.log 2 : ℂ), (catalanConstant : ℂ)] :=
    algebraicIndependent_pi_log2_catalan.restrictScalars
      (algebraMap ℚ (algebraicClosure ℚ ℂ)).injective
  have hC : Transcendental ℚ (catalanConstant : ℂ) := by
    simpa using hQ.transcendental 2
  intro ⟨p, hp0, hp⟩
  refine hC ⟨p, hp0, ?_⟩
  rw [Polynomial.aeval_def, show (algebraMap ℚ ℂ) = Complex.ofRealHom.comp (algebraMap ℚ ℝ) from
    RingHom.ext (fun q => by simp)]
  change Polynomial.eval₂ (Complex.ofRealHom.comp (algebraMap ℚ ℝ))
    (Complex.ofRealHom catalanConstant) p = 0
  rw [← Polynomial.hom_eval₂, ← Polynomial.aeval_def, hp, map_zero]

end OAI.NumberTheory.Transcendence.Catalan
