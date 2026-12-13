module

public import OAI.NumberTheory.Transcendence.Catalan.Integrals
public import OAI.NumberTheory.Transcendence.Catalan.Kummer
public import OAI.NumberTheory.Transcendence.Curves.Integrals.Line
public import OAI.NumberTheory.Transcendence.Curves.Paths.GalMatrix
public import OAI.NumberTheory.Transcendence.Deep.Lisse.EtGalois
public import OAI.NumberTheory.Transcendence.Torsion.ZHat
public import OAI.NumberTheory.Transcendence.Proofs.CurvePeriodFoundations
import Mathlib.Data.ZMod.Basic

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Catalan

open Complex IntermediateField Curves Analytic Topology Filter Series Matrix

attribute [local instance] Curves.analyticCurve

local instance instCurveTopoCatalan : CurveTopo := CurveTopo.assembled
local instance instPerfectCatalan : Curves.Perfect := Perfect.assembled
local instance instFreeLineCatalan : FreeLine := FreeLine.assembled
local instance instProGaloisCatalan : ProGalois := ProGalois.assembled

instance instFactThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

abbrev p3 : Nat.Primes := ⟨3, Nat.prime_three⟩

abbrev ιK0 : K0 →+* ℂ := algebraMap K0 ℂ

/-! ## Rational basepoints, path `-1 → i`, normal basis, and Galois element -/

def negOneK0 : K0 := ⟨-1, K0.neg_mem K0.one_mem⟩
def iK0 : K0 := ⟨I, I_mem_K0⟩
def zeta3K0 : K0 := ⟨zeta3, zeta3_mem_K0⟩

lemma zeta3K0_cubed : zeta3K0 ^ 3 = 1 := Subtype.ext zeta3_cubed
lemma zeta3K0_sq_add : zeta3K0 ^ 2 + zeta3K0 + 1 = 0 := Subtype.ext zeta3_sq_add
lemma zeta3K0_ne_one : zeta3K0 ≠ 1 := fun h => zeta3_ne_one (congrArg Subtype.val h)

def xPt : Sol (RingHom.id K0) line.R :=
  polePt poles (RingHom.id K0) negOneK0 fun i => by
    cases i <;> simp only [poles_false, poles_true, RingHom.id_apply, isUnit_iff_ne_zero]
    · intro h; have := congrArg (fun z : K0 => (z : ℂ)) h
      simp [negOneK0] at this
    · intro h; have := congrArg (fun z : K0 => (z : ℂ)) h
      norm_num [negOneK0] at this

def yPt : Sol (RingHom.id K0) line.R :=
  polePt poles (RingHom.id K0) iK0 fun i => by
    cases i <;> simp only [poles_false, poles_true, RingHom.id_apply, isUnit_iff_ne_zero]
    · intro h; have := congrArg (fun z : K0 => (z : ℂ)) h
      simp [iK0] at this
    · intro h; have := congrArg (fun z : K0 => (z : ℂ).im) h
      simp [iK0] at this

abbrev xc : Sol ιK0 line.R := xPt.extend ιK0
abbrev yc : Sol ιK0 line.R := yPt.extend ιK0

@[simp] theorem xc_t : xc line.t = (-1 : ℂ) := by
  change ιK0 (xPt line.t) = (-1 : ℂ)
  simp [xPt, negOneK0, ιK0]

@[simp] theorem yc_t : yc line.t = I := by
  change ιK0 (yPt line.t) = I
  simp [yPt, iK0, ιK0]

theorem poleEquiv_xc : poleEquiv poles ιK0 xc = ptNegOne := by
  ext
  change xc line.t = (-1 : ℂ)
  exact xc_t

theorem poleEquiv_yc : poleEquiv poles ιK0 yc = ptI := by
  ext
  change yc line.t = I
  exact yc_t

def gammaPath : πpath xc yc :=
  (PathBasis.viaHomeo (poleEquiv poles ιK0) xc yc).symm
    ((Path.Homotopic.Quotient.mk gammaDom).cast poleEquiv_xc poleEquiv_yc)

theorem gammaPath_map_poleEquiv :
    gammaPath.map (poleEquiv poles ιK0 : C(Sol ιK0 line.R, poleDomain (poleMap poles ιK0))) =
      (Path.Homotopic.Quotient.mk gammaDom).cast poleEquiv_xc poleEquiv_yc := by
  change (PathBasis.viaHomeo (poleEquiv poles ιK0) xc yc) gammaPath = _
  dsimp [gammaPath]
  exact (PathBasis.viaHomeo (poleEquiv poles ιK0) xc yc).apply_symm_apply _

def bBasis : PathBasis (Sol ιK0 line.R) Bool :=
  (poleLine_normal poles ιK0).choose

theorem bBasis_spec (x : Sol ιK0 line.R) (i j : Bool) :
    bBasis.firstPeriod (poleDlog poles) x i j = if i = j then tatePeriod else 0 :=
  (poleLine_normal poles ιK0).choose_spec x i j

theorem bBasis_gen_integral (x : Sol ιK0 line.R) (i j : Bool) :
    iteratedIntegral (bBasis.gen x j) [oneForm ιK0 (poleDlog poles i)] =
      if i = j then tatePeriod else 0 := by
  have h := bBasis_spec x i j
  change regularHolonomy (poleDlog poles) .top (bBasis.gen x j) [i] = _ at h
  rw [regularHolonomy_apply _ _ (by trivial)] at h
  simpa [regularWord] using h

def catalanSigma : Gal(ℂ/ℚ) := exists_catalan_gal.choose

theorem catalanSigma_K0 : ∀ x ∈ K0, catalanSigma x = x :=
  exists_catalan_gal.choose_spec.1

theorem catalanSigma_mu : ∀ n : ℕ, ∀ ζ : ℂ, ζ ^ (3 ^ n) = 1 → catalanSigma ζ = ζ :=
  exists_catalan_gal.choose_spec.2.1

theorem catalanSigma_1mI : ∀ n : ℕ, ∀ r : ℂ, r ^ (3 ^ n) = 1 - I → catalanSigma r = r :=
  exists_catalan_gal.choose_spec.2.2.1

theorem catalanSigma_alpha : ∀ w : ℂ, w ^ 3 = alphaI → catalanSigma w ≠ w :=
  exists_catalan_gal.choose_spec.2.2.2

theorem catalanSigma_two : ∀ n : ℕ, ∀ r : ℂ, r ^ (3 ^ n) = 2 → catalanSigma r = r :=
  sigma_fixes_two_roots catalanSigma catalanSigma_K0 catalanSigma_mu catalanSigma_1mI

def σGK : GK K0 :=
  ⟨galRes catalanSigma, ((qPart K0).mem_fixingSubgroup_iff (galRes catalanSigma)).mpr fun x hx =>
    Subtype.ext (by rw [coe_galRes]; exact catalanSigma_K0 x.1 hx)⟩

@[simp] theorem galRes_catalanSigma : galRes catalanSigma = (σGK : GQ) := rfl

theorem catalanSigma_xc (r : line.R) : catalanSigma (xc r) = xc r :=
  catalanSigma_K0 (xc r) (by change ιK0 (xPt r) ∈ K0; exact (xPt r).2)

theorem catalanSigma_yc (r : line.R) : catalanSigma (yc r) = yc r :=
  catalanSigma_K0 (yc r) (by change ιK0 (yPt r) ∈ K0; exact (yPt r).2)

theorem conj_xc : Sol.Conj catalanSigma xc xc := catalanSigma_xc
theorem conj_yc : Sol.Conj catalanSigma yc yc := catalanSigma_yc

def δ : ProPath yc yc :=
  (ProPath.of gammaPath).symm.trans (ProPath.galK xPt yPt σGK (ProPath.of gammaPath))

/-! ## Weight-1 Kummer covers and Galois invariance of weight 1 -/

lemma isUnit_natCast_line (m : ℕ) (hm : m ≠ 0) : IsUnit ((m : ℕ) : line.R) := by
  have hmK : IsUnit ((m : ℕ) : K0) := Ne.isUnit (Nat.cast_ne_zero.mpr hm)
  simpa using hmK.map (algebraMap K0 line.R)

def kummerRoot (i : Bool) (n : ℕ) : EtRoot line.R where
  n := 3 ^ n
  ne := pow_ne_zero n (by decide)
  t := (poleUnit poles i).val
  t_unit := (poleUnit poles i).isUnit
  n_unit := isUnit_natCast_line (3 ^ n) (pow_ne_zero n (by decide))

abbrev kummerEt (i : Bool) (n : ℕ) : FinEt K0 line.R :=
  FinEt.of K0 line.R (kummerRoot i n).Alg

def kummerToHom {i : Bool} {n : ℕ} {x : Sol ιK0 line.R}
    (u : (kummerEt i n).Fiber x) : (kummerRoot i n).Alg →+* ℂ :=
  u.toRingHom

def kummerEval {i : Bool} {n : ℕ} {x : Sol ιK0 line.R}
    (u : (kummerEt i n).Fiber x) : ℂ :=
  kummerToHom u (kummerRoot i n).root

lemma kummerEval_pow {i : Bool} {n : ℕ} {x : Sol ιK0 line.R}
    (u : (kummerEt i n).Fiber x) :
    (kummerEval u) ^ (3 ^ n) = x (poleUnit poles i).val := by
  dsimp [kummerEval]
  change (kummerToHom u (kummerRoot i n).root) ^ (kummerRoot i n).n = _
  rw [← map_pow, (kummerRoot i n).root_pow]
  exact u.commutes (kummerRoot i n).t

lemma kummerEval_ne_zero {i : Bool} {n : ℕ} {x : Sol ιK0 line.R}
    (u : (kummerEt i n).Fiber x) : kummerEval u ≠ 0 := by
  intro hz
  have hp := kummerEval_pow u
  rw [hz, zero_pow (pow_ne_zero n (by decide))] at hp
  exact ((poleUnit poles i).isUnit.map x.toRingHom).ne_zero hp.symm

lemma finite_roots_pow_eq_one (m : ℕ) (hm : m ≠ 0) :
    {z : ℂ | z ^ m = 1}.Finite := by
  have hne : (Polynomial.X ^ m - 1 : Polynomial ℂ) ≠ 0 :=
    Polynomial.X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hm) 1
  have hsub : {z : ℂ | z ^ m = 1} ⊆ {z : ℂ | (Polynomial.X ^ m - 1 : Polynomial ℂ).IsRoot z} := by
    intro z hz
    simpa [Polynomial.IsRoot.def, sub_eq_zero] using hz
  exact (Polynomial.finite_setOfPred_isRoot hne).subset hsub

theorem kummerEt_tr_of (i : Bool) (n : ℕ) {x y : Sol ιK0 line.R}
    (γ : πpath x y) (u : (kummerEt i n).Fiber x) :
    kummerEval ((kummerEt i n).tr (.of γ) u) =
      kummerEval u *
        Complex.exp ((1 / ((3 ^ n : ℕ) : ℂ)) * iteratedIntegral γ [oneForm ιK0 (poleDlog poles i)]) := by
  let B := kummerEt i n
  let P := kummerRoot i n
  let hp : IsCoveringMap (B.proj ιK0) := (B.proj_finCovering ιK0).covering
  let a : Pfiber (B.proj ιK0) x := (B.fiberEquiv x).symm u
  let b' : Pfiber (B.proj ιK0) y := hp.monodromy γ a
  have hv_eq : B.tr (.of γ) u = B.fiberEquiv y b' := by
    rw [FinEt.tr, PathAction.proAct_of]
    rfl
  obtain ⟨Γ, hΓ⟩ := (Covering.monodromy_eq_iff hp γ a b').mp rfl
  let Γ₀ : Path a.val b'.val := Γ.out
  have hΓmk : Path.Homotopic.Quotient.mk Γ₀ = Γ := Quotient.out_eq Γ
  let projC : C(Sol ιK0 B, Sol ιK0 line.R) := ⟨B.proj ιK0, hp.continuous⟩
  let qPath : Path (B.proj ιK0 a.val) (B.proj ιK0 b'.val) := Γ₀.map hp.continuous
  have hqPath_eq : Path.Homotopic.Quotient.mk qPath = γ.cast a.property b'.property := by
    change (Path.Homotopic.Quotient.mk Γ₀).map projC = _
    rw [hΓmk]
    exact hΓ
  let ω := oneForm ιK0 (poleDlog poles i)
  let Ival : unitInterval → ℂ := fun t =>
    iteratedIntegral (.mk (qPath.subpath 0 t)) [ω]
  have hIval_cont : Continuous Ival := by
    rw [continuous_iff_continuousAt]
    intro t
    exact (single_deriv ..).branch_continuousAt qPath.continuous.continuousAt
      (branchAt_subpath qPath 0 t)
  have hu0 : kummerToHom (B.fiberEquiv _ ⟨Γ₀ 0, rfl⟩) P.root = kummerEval u := by
    change (Γ₀ 0).toRingHom (P.root : B.carrier) = _
    rw [Γ₀.source]; rfl
  have hu1 : kummerToHom (B.fiberEquiv _ ⟨Γ₀ 1, rfl⟩) P.root = kummerEval (B.tr (.of γ) u) := by
    change (Γ₀ 1).toRingHom (P.root : B.carrier) = _
    rw [Γ₀.target, hv_eq]; rfl
  have hg_ne (t : unitInterval) : (Γ₀ t).toRingHom (P.root : B.carrier) ≠ 0 := by
    intro h0
    have hpow : (kummerToHom (B.fiberEquiv _ ⟨Γ₀ t, rfl⟩) P.root) ^ P.n =
        (B.proj ιK0 (Γ₀ t)) P.t := by
      rw [← map_pow, P.root_pow]
      exact (B.fiberEquiv _ ⟨Γ₀ t, rfl⟩).commutes P.t
    have h0' : kummerToHom (B.fiberEquiv _ ⟨Γ₀ t, rfl⟩) P.root = 0 := h0
    rw [h0', zero_pow P.ne] at hpow
    exact (P.t_unit.map (B.proj ιK0 (Γ₀ t)).toRingHom).ne_zero hpow.symm
  have h0_ne : kummerEval u ≠ 0 := kummerEval_ne_zero u
  have hcont_g : Continuous (fun t : unitInterval => (Γ₀ t).toRingHom (P.root : B.carrier)) := by
    letI : Algebra K0 B.carrier := B.alg
    have happly : Continuous (fun s : Sol ιK0 B.carrier => s (P.root : B.carrier)) :=
      Sol.continuous_apply _
    exact happly.comp Γ₀.continuous
  let f : unitInterval → ℂ := fun t =>
    ((Γ₀ t).toRingHom (P.root : B.carrier) / kummerEval u) /
      Complex.exp ((1 / ((3 ^ n : ℕ) : ℂ)) * Ival t)
  have hf_cont : Continuous f :=
    (hcont_g.div_const _).div (Continuous.cexp (continuous_const.mul hIval_cont))
      (fun _ => Complex.exp_ne_zero _)
  have hpow_t (t : unitInterval) :
      Complex.exp (Ival t) = ((B.proj ιK0 (Γ₀ t)) P.t) / ((B.proj ιK0 (Γ₀ 0)) P.t) := by
    have hmap : Ival t =
        iteratedIntegral ((Path.Homotopic.Quotient.mk (qPath.subpath 0 t)).map
            (poleEquiv poles ιK0 : C(Sol ιK0 line.R, poleDomain (poleMap poles ιK0))))
          [poleForm (poleMap poles ιK0) i] := by
      have hpm := congrArg (fun s : Series ℂ Bool .top => s [i])
        (poleHolonomy_map poles (Path.Homotopic.Quotient.mk (qPath.subpath 0 t)) .top)
      simpa [poleHolonomy, holonomy_apply, regularHolonomy_apply, ω, Ival] using hpm.symm
    rw [hmap, exp_single_pole (poleMap poles ιK0) i]
    have hpt (s : unitInterval) :
        ((poleEquiv poles ιK0 (qPath s) : ℂ) - poleMap poles ιK0 i) = (B.proj ιK0 (Γ₀ s)) P.t := by
      change (B.proj ιK0 (Γ₀ s)) line.t - ιK0 (poles i) =
        (B.proj ιK0 (Γ₀ s)) (poleUnit poles i).val
      rw [poleUnit_val, map_sub, Sol.commutes]
    exact congrArg₂ (· / ·) (hpt t) (hpt 0)
  have hf_pow (t : unitInterval) : (f t) ^ (3 ^ n) = 1 := by
    dsimp [f]
    rw [div_pow, div_pow, ← Complex.exp_nat_mul]
    have h3ne : ((3 ^ n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (pow_ne_zero n (by decide))
    rw [show ((3 ^ n : ℕ) : ℂ) * ((1 / ((3 ^ n : ℕ) : ℂ)) * Ival t) = Ival t by
      field_simp [h3ne]]
    rw [hpow_t t]
    have hnum : ((Γ₀ t) (P.root : B.carrier)) ^ (3 ^ n) = (B.proj ιK0 (Γ₀ t)) P.t := by
      change (kummerToHom (B.fiberEquiv _ ⟨Γ₀ t, rfl⟩) P.root) ^ P.n = _
      rw [← map_pow, P.root_pow]
      exact (B.fiberEquiv _ ⟨Γ₀ t, rfl⟩).commutes P.t
    have hden : (kummerEval u) ^ (3 ^ n) = (B.proj ιK0 (Γ₀ 0)) P.t := by
      rw [← hu0]
      change (kummerToHom (B.fiberEquiv _ ⟨Γ₀ 0, rfl⟩) P.root) ^ P.n = _
      rw [← map_pow, P.root_pow]
      exact (B.fiberEquiv _ ⟨Γ₀ 0, rfl⟩).commutes P.t
    rw [hnum, hden]
    have hden_ne : (B.proj ιK0 (Γ₀ 0)) P.t ≠ 0 := by rw [← hden]; exact pow_ne_zero _ h0_ne
    have hden2_ne : (B.proj ιK0 (Γ₀ t)) P.t / (B.proj ιK0 (Γ₀ 0)) P.t ≠ 0 :=
      div_ne_zero (by rw [← hnum]; exact pow_ne_zero _ (hg_ne t)) hden_ne
    exact div_self hden2_ne
  have hconst : f 1 = f 0 := by
    have hfin := finite_roots_pow_eq_one (3 ^ n) (pow_ne_zero n (by decide))
    have hsub : Set.range f ⊆ {z : ℂ | z ^ (3 ^ n) = 1} := by
      rintro _ ⟨t, rfl⟩; exact hf_pow t
    exact (hfin.countable.isTotallyDisconnected _ hsub (isPreconnected_range hf_cont)
      (Set.mem_range_self 1) (Set.mem_range_self 0))
  have hf0 : f 0 = 1 := by
    have hsub00 : qPath.subpath 0 0 = Path.refl (qPath 0) := by ext s; simp [Path.subpath]
    have hI0 : Ival 0 = 0 := by
      dsimp [Ival]
      erw [hsub00]
      simp
    dsimp [f]
    rw [hI0]
    change (kummerToHom (B.fiberEquiv _ ⟨Γ₀ 0, rfl⟩) P.root / kummerEval u) /
      Complex.exp ((1 / ((3 ^ n : ℕ) : ℂ)) * 0) = 1
    rw [hu0, mul_zero, Complex.exp_zero, div_one, div_self h0_ne]
  have hf1 : f 1 = 1 := hconst.trans hf0
  have hI1 : Ival 1 = iteratedIntegral γ [ω] := by
    dsimp [Ival]
    have hsub01 : qPath.subpath 0 1 = qPath.cast qPath.source qPath.target := by
      ext s r; simp [Path.subpath]; rfl
    have hmk_cast : Path.Homotopic.Quotient.mk (qPath.subpath 0 1) =
        (Path.Homotopic.Quotient.mk qPath).cast qPath.source qPath.target := by
      erw [hsub01]
      exact Quotient.sound ⟨Path.Homotopy.refl _⟩
    erw [hmk_cast, iteratedIntegral_cast, hqPath_eq, iteratedIntegral_cast]
  dsimp [f] at hf1
  have hval1 : (Γ₀ 1) (P.root : B.carrier) = kummerEval (B.tr (.of γ) u) := hu1
  erw [hval1, hI1, div_eq_one_iff_eq (Complex.exp_ne_zero _), div_eq_iff h0_ne] at hf1
  rw [hf1, mul_comm]

theorem kummerEt_fiber_nonempty (i : Bool) (n : ℕ) (x : Sol ιK0 line.R) :
    Nonempty ((kummerEt i n).Fiber x) := by
  let poly : Polynomial ℂ := Polynomial.X ^ (kummerRoot i n).n - Polynomial.C (x (kummerRoot i n).t)
  have hnat : poly.natDegree = (kummerRoot i n).n := by
    dsimp [poly]; exact Polynomial.natDegree_X_pow_sub_C
  have hdeg : poly.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hnat
      exact (kummerRoot i n).ne hnat.symm), hnat]
    exact_mod_cast (kummerRoot i n).ne
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root poly hdeg
  have hrp : r ^ (kummerRoot i n).n = x (kummerRoot i n).t := by
    simpa [poly, Polynomial.IsRoot.def, sub_eq_zero] using hr
  exact ⟨(kummerRoot i n).lift x.toRingHom r hrp⟩

lemma catalanSigma_negOne_pow_root (n : ℕ) {r : ℂ} (hr : r ^ (3 ^ n) = -1) :
    catalanSigma r = r := by
  have h1 : (-r) ^ (3 ^ n) = 1 := by
    rw [neg_pow, Odd.neg_one_pow (Odd.pow (by decide : Odd 3)), hr]; ring
  have hσ := catalanSigma_mu n (-r) h1
  rw [map_neg] at hσ
  exact neg_inj.mp hσ

lemma catalanSigma_I_pow_root (n : ℕ) {r : ℂ} (hr : r ^ (3 ^ n) = I) :
    catalanSigma r = r := by
  let iroot : ℂ := (-1 : ℂ) ^ n * I
  have hiroot_pow : iroot ^ (3 ^ n) = I := by
    clear hr
    induction n with
    | zero => simp [iroot]
    | succ k ih =>
      rw [pow_succ', pow_mul]
      have hstep : ((-1 : ℂ) ^ (k + 1) * I) ^ 3 = (-1 : ℂ) ^ k * I := by
        have hi3 : I ^ 3 = -I := by rw [pow_succ', I_sq]; ring
        have hm1_3 : ((-1 : ℂ) ^ (k + 1)) ^ 3 = (-1 : ℂ) ^ (k + 1) := by
          rcases Nat.even_or_odd (k + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
          · rw [hm]; simp
          · rw [hm]; simp [pow_add]; norm_num
        calc ((-1 : ℂ) ^ (k + 1) * I) ^ 3
            = ((-1 : ℂ) ^ (k + 1)) ^ 3 * I ^ 3 := by ring
          _ = (-1 : ℂ) ^ (k + 1) * (-I) := by rw [hm1_3, hi3]
          _ = (-1 : ℂ) ^ k * I := by rw [pow_succ']; ring
      dsimp [iroot] at ih ⊢
      rw [hstep, ih]
  have hiroot_ne : iroot ≠ 0 := by
    intro h0; rw [h0, zero_pow (pow_ne_zero n (by decide))] at hiroot_pow
    exact Complex.I_ne_zero hiroot_pow.symm
  have hq : (r / iroot) ^ (3 ^ n) = 1 := by
    rw [div_pow, hr, hiroot_pow, div_self Complex.I_ne_zero]
  have hσq := catalanSigma_mu n (r / iroot) hq
  have hσi : catalanSigma iroot = iroot :=
    catalanSigma_K0 iroot (K0.mul_mem (K0.pow_mem (K0.neg_mem K0.one_mem) n) I_mem_K0)
  rw [map_div₀, hσi, div_eq_div_iff hiroot_ne hiroot_ne] at hσq
  exact mul_right_cancel₀ hiroot_ne hσq

lemma catalanSigma_negTwo_pow_root (n : ℕ) {r : ℂ} (hr : r ^ (3 ^ n) = -2) :
    catalanSigma r = r := by
  have h1 : (-r) ^ (3 ^ n) = 2 := by
    rw [neg_pow, Odd.neg_one_pow (Odd.pow (by decide : Odd 3)), hr]; ring
  have hσ := catalanSigma_two n (-r) h1
  rw [map_neg] at hσ
  exact neg_inj.mp hσ

lemma catalanSigma_Im1_pow_root (n : ℕ) {r : ℂ} (hr : r ^ (3 ^ n) = I - 1) :
    catalanSigma r = r := by
  have h1 : (-r) ^ (3 ^ n) = 1 - I := by
    rw [neg_pow, Odd.neg_one_pow (Odd.pow (by decide : Odd 3)), hr]; ring
  have hσ := catalanSigma_1mI n (-r) h1
  rw [map_neg] at hσ
  exact neg_inj.mp hσ

theorem kummerEt_conj_xc_id (i : Bool) (n : ℕ) (u : (kummerEt i n).Fiber xc) :
    Sol.conj catalanSigma catalanSigma_xc u = u := by
  apply ((kummerRoot i n).equiv _).injective
  ext1
  change catalanSigma (kummerEval u) = kummerEval u
  have hpow := kummerEval_pow u
  cases i
  · rw [poleUnit_val, map_sub, xc_t, Sol.commutes, poles_false, map_zero, sub_zero] at hpow
    exact catalanSigma_negOne_pow_root n hpow
  · rw [poleUnit_val, map_sub, xc_t, Sol.commutes, poles_true, map_one] at hpow
    have hpow' : (kummerEval u) ^ (3 ^ n) = -2 := by rw [hpow]; norm_num
    exact catalanSigma_negTwo_pow_root n hpow'

theorem kummerEt_conj_yc_id (i : Bool) (n : ℕ) (u : (kummerEt i n).Fiber yc) :
    Sol.conj catalanSigma catalanSigma_yc u = u := by
  apply ((kummerRoot i n).equiv _).injective
  ext1
  change catalanSigma (kummerEval u) = kummerEval u
  have hpow := kummerEval_pow u
  cases i
  · rw [poleUnit_val, map_sub, yc_t, Sol.commutes, poles_false, map_zero, sub_zero] at hpow
    exact catalanSigma_I_pow_root n hpow
  · rw [poleUnit_val, map_sub, yc_t, Sol.commutes, poles_true, map_one] at hpow
    exact catalanSigma_Im1_pow_root n hpow

lemma kummerEt_loop_chars (i : Bool) (n : ℕ) (u₀ : (kummerEt i n).Fiber yc)
    (p : ProPath yc yc) :
    kummerEval ((kummerEt i n).tr p u₀) / kummerEval u₀ =
      Complex.exp (2 * Real.pi * I *
        (((bBasis.proBetti (ZMod (3 ^ n)) 1 p [i]).val : ℕ) : ℂ) / ((3 ^ n : ℕ) : ℂ)) := by
  let B := kummerEt i n
  let χ : ProPath yc yc → ℂ := fun q => kummerEval (B.tr q u₀) / kummerEval u₀
  let ψ : ProPath yc yc → ℂ := fun q =>
    Complex.exp (2 * Real.pi * I *
      (((bBasis.proBetti (ZMod (3 ^ n)) 1 q [i]).val : ℕ) : ℂ) / ((3 ^ n : ℕ) : ℂ))
  have hχ_lc : IsLocallyConstant χ :=
    (B.lc yc yc u₀).comp (fun v : B.Fiber yc => kummerEval v / kummerEval u₀)
  have hχ_cont : Continuous χ := hχ_lc.continuous
  have hψ_cont : Continuous ψ := by
    refine Continuous.cexp ?_
    have hcoeff : Continuous (fun q : ProPath yc yc => bBasis.proBetti (ZMod (3 ^ n)) 1 q [i]) :=
      (Series.continuous_get [i]).comp bBasis.continuous_proBetti
    have hval : Continuous (fun a : ZMod (3 ^ n) =>
        (2 * Real.pi * I * ((a.val : ℕ) : ℂ) / ((3 ^ n : ℕ) : ℂ))) :=
      continuous_of_discreteTopology
    exact hval.comp hcoeff
  have h_of (γ : πpath yc yc) : χ (.of γ) = ψ (.of γ) := by
    have h0 : kummerEval u₀ ≠ 0 := kummerEval_ne_zero u₀
    let F_χ : FundamentalGroup (Sol ιK0 line.R) yc →* ℂ :=
      { toFun := fun g => χ (.of g)
        map_one' := by
          change χ (.refl yc) = 1
          dsimp [χ]; rw [FinEt.tr_refl]
          exact div_self h0
        map_mul' := fun g₁ g₂ => by
          change χ (.of (g₂.trans g₁)) = χ (.of g₁) * χ (.of g₂)
          dsimp [χ]
          rw [kummerEt_tr_of, kummerEt_tr_of, kummerEt_tr_of]
          have htr := iteratedIntegral_trans g₂ g₁ [oneForm ιK0 (poleDlog poles i)]
          have hadd : iteratedIntegral (g₂.trans g₁) [oneForm ιK0 (poleDlog poles i)] =
              iteratedIntegral g₁ [oneForm ιK0 (poleDlog poles i)] +
              iteratedIntegral g₂ [oneForm ιK0 (poleDlog poles i)] := by
            simpa [Series.sum_splits_cons, add_comm] using htr
          rw [hadd, mul_add, Complex.exp_add]
          field_simp [h0] }
    let F_ψ : FundamentalGroup (Sol ιK0 line.R) yc →* ℂ :=
      { toFun := fun g => ψ (.of g)
        map_one' := by
          change ψ (.refl yc) = 1
          simp [ψ]
        map_mul' := fun g₁ g₂ => by
          change ψ (.of (g₂.trans g₁)) = ψ (.of g₁) * ψ (.of g₂)
          dsimp [ψ]
          rw [PathBasis.proBetti_of, PathBasis.proBetti_of, PathBasis.proBetti_of,
            bBasis.betti_trans]
          have hmul : (bBasis.betti (ZMod (3 ^ n)) 1 g₁ * bBasis.betti (ZMod (3 ^ n)) 1 g₂) [i] =
              bBasis.betti (ZMod (3 ^ n)) 1 g₁ [i] + bBasis.betti (ZMod (3 ^ n)) 1 g₂ [i] := by
            rw [Series.mul_apply _ _ (by simp), Series.sum_splits_cons]
            simp [add_comm]
          rw [hmul, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
          have : NeZero (3 ^ n) := ⟨pow_ne_zero n (by decide)⟩
          set a := bBasis.betti (ZMod (3 ^ n)) 1 g₁ [i]
          set b := bBasis.betti (ZMod (3 ^ n)) 1 g₂ [i]
          have hdiv : ((3 ^ n : ℕ) : ℤ) ∣ ((a.val + b.val : ℤ) - (a + b).val) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            push_cast
            simp [a, b]
          obtain ⟨k, hk⟩ := hdiv
          refine ⟨-k, ?_⟩
          have hkC : ((a + b).val : ℂ) = (a.val : ℂ) + (b.val : ℂ) - (k : ℂ) * ((3 ^ n : ℕ) : ℂ) := by
            have hk' : ((a + b).val : ℤ) = (a.val : ℤ) + (b.val : ℤ) - (k : ℤ) * (3 ^ n : ℕ) := by
              linarith
            exact_mod_cast hk'
          have h3ne : ((3 ^ n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (pow_ne_zero n (by decide))
          rw [hkC]
          field_simp [h3ne]
          push_cast
          ring }
    have hgen : ∀ j : Bool, F_χ (bBasis.gen yc j) = F_ψ (bBasis.gen yc j) := by
      intro j
      dsimp [F_χ, F_ψ, χ, ψ]
      rw [kummerEt_tr_of, PathBasis.proBetti_of, PathBasis.betti_gen]
      rw [mul_div_cancel_left₀ _ h0, bBasis_gen_integral]
      have hX : ((1 + Series.X j : TWords (ZMod (3 ^ n)) Bool 1) [i]) =
          if j = i then (1 : ZMod (3 ^ n)) else 0 := by
        simp [Series.X_apply]
      rw [hX]
      by_cases hij : i = j
      · subst j
        simp only [ite_true]
        cases hn : n with
        | zero =>
          have hsub : (1 : ZMod (3 ^ 0)) = 0 := by decide
          simp [tatePeriod, hsub]
        | succ m =>
          have h1lt : 1 < 3 ^ (m + 1) :=
            Nat.one_lt_pow (Nat.succ_ne_zero m) (by decide)
          have h1val : ((1 : ZMod (3 ^ (m + 1))).val : ℕ) = 1 := by
            rw [ZMod.val_one'' h1lt.ne']
          rw [h1val]
          simp [tatePeriod]
          ring_nf
      · have hji : j ≠ i := Ne.symm hij
        simp [hij, hji]
    have hhom := bBasis.hom_ext hgen
    exact DFunLike.congr_fun hhom γ
  induction p using ProPath.induction with
  | closed => exact isClosed_eq hχ_cont hψ_cont
  | of γ => exact h_of γ

lemma proBetti_zmod_pow_coeff (n : ℕ) (q : ProPath yc yc) (i : Bool) :
    PadicInt.toZModPow n ((bBasis.proBetti ℤ_[3] 2 q) [i]) =
      bBasis.proBetti (ZMod (3 ^ n)) 1 q [i] := by
  have h1 : (trunc (show Bound.fin 1 ≤ .fin 2 by simp)
      (bBasis.proBetti (ZMod (3 ^ n)) 2 q)) [i] =
      bBasis.proBetti (ZMod (3 ^ n)) 1 q [i] := by
    rw [bBasis.trunc_proBetti]
  have h2 : (Series.map (ZHat.mod (3 ^ n)) (bBasis.proBetti ZHat 2 q)) [i] =
      bBasis.proBetti (ZMod (3 ^ n)) 2 q [i] := by
    rw [bBasis.map_proBetti (ZHat.continuous_mod (3 ^ n)) q]
  have h3 : (Series.map (ZHat.proj p3) (bBasis.proBetti ZHat 2 q)) [i] =
      bBasis.proBetti ℤ_[3] 2 q [i] := by
    rw [bBasis.map_proBetti (ZHat.continuous_proj p3) q]
  rw [Series.trunc_apply _ _ (by simp)] at h1
  rw [Series.map_apply] at h2 h3
  rw [← h3, ZHat.proj_apply, ← ZHat.mod_prime_pow p3 n, h2, h1]

theorem δ_weight1_zero (i : Bool) : (bBasis.proBetti ℤ_[3] 2 δ) [i] = 0 := by
  refine PadicInt.ext_of_toZModPow.mp fun n => ?_
  rw [proBetti_zmod_pow_coeff]
  obtain ⟨q₀⟩ := kummerEt_fiber_nonempty i n yc
  let B := kummerEt i n
  let p₀ : B.Fiber xc := (B.tr (.of gammaPath)).symm q₀
  have hrel : ProPath.GalRel catalanSigma (.of gammaPath) (ProPath.galK xPt yPt σGK (.of gammaPath)) :=
    ProPath.galK_rel xPt yPt σGK (.of gammaPath) rfl
  have hconj := hrel.tr_conj B p₀
  rw [kummerEt_conj_xc_id i n p₀, kummerEt_conj_yc_id i n _] at hconj
  have htrδ : B.tr δ q₀ = q₀ := by
    dsimp [δ]
    rw [FinEt.tr_trans, FinEt.tr_symm]
    change B.tr (ProPath.galK xPt yPt σGK (ProPath.of gammaPath)) p₀ = q₀
    rw [hconj]
    simp [p₀]
  have hloop := kummerEt_loop_chars i n q₀ δ
  rw [htrδ, div_self (kummerEval_ne_zero q₀)] at hloop
  have hexp1 : Complex.exp (2 * Real.pi * I *
      (((bBasis.proBetti (ZMod (3 ^ n)) 1 δ [i]).val : ℕ) : ℂ) / ((3 ^ n : ℕ) : ℂ)) = 1 :=
    hloop.symm
  rw [Complex.exp_eq_one_iff] at hexp1
  obtain ⟨m, hm⟩ := hexp1
  have h3ne : ((3 ^ n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (pow_ne_zero n (by decide))
  have h2pi_ne : (2 : ℂ) * Real.pi * I ≠ 0 := by simp [Real.pi_ne_zero]
  have hm_eq : (((bBasis.proBetti (ZMod (3 ^ n)) 1 δ [i]).val : ℕ) : ℂ) = (m : ℂ) * ((3 ^ n : ℕ) : ℂ) := by
    have hm' : (2 * Real.pi * I) * (((bBasis.proBetti (ZMod (3 ^ n)) 1 δ [i]).val : ℕ) : ℂ) =
        (2 * Real.pi * I) * ((m : ℂ) * ((3 ^ n : ℕ) : ℂ)) := by
      have : 2 * Real.pi * I * (((bBasis.proBetti (ZMod (3 ^ n)) 1 δ [i]).val : ℕ) : ℂ) /
          ((3 ^ n : ℕ) : ℂ) = m * (2 * Real.pi * I) := hm
      field_simp [h3ne] at this ⊢
      linear_combination this
    exact mul_left_cancel₀ h2pi_ne hm'
  have hm_int : ((bBasis.proBetti (ZMod (3 ^ n)) 1 δ [i]).val : ℤ) = m * (3 ^ n : ℕ) := by
    exact_mod_cast hm_eq
  have hpow_pos : (0 : ℤ) < (3 ^ n : ℕ) := by positivity
  have hlt : ((bBasis.proBetti (ZMod (3 ^ n)) 1 δ [i]).val : ℤ) < (3 ^ n : ℕ) :=
    Int.ofNat_lt.mpr (ZMod.val_lt _)
  have hnonneg : (0 : ℤ) ≤ (bBasis.proBetti (ZMod (3 ^ n)) 1 δ [i]).val := Int.natCast_nonneg _
  have hm0 : m = 0 := by
    have hm_le : m ≤ 0 := by nlinarith
    have hm_ge : 0 ≤ m := by nlinarith
    omega
  have hval0 : (bBasis.proBetti (ZMod (3 ^ n)) 1 δ [i]).val = 0 := by
    have h0 : ((bBasis.proBetti (ZMod (3 ^ n)) 1 δ [i]).val : ℤ) = 0 := by rw [hm_int, hm0]; simp
    exact_mod_cast h0
  exact ZMod.val_injective (3 ^ n) (by simpa using hval0)

theorem galK_loop_weight1 (ℓ : ProPath yc yc) (i : Bool) :
    (bBasis.proBetti ℤ_[3] 2 (ProPath.galK yPt yPt σGK ℓ)) [i] =
      (bBasis.proBetti ℤ_[3] 2 ℓ) [i] := by
  refine PadicInt.ext_of_toZModPow.mp fun n => ?_
  rw [proBetti_zmod_pow_coeff, proBetti_zmod_pow_coeff]
  obtain ⟨q₀⟩ := kummerEt_fiber_nonempty i n yc
  let B := kummerEt i n
  have hrel : ProPath.GalRel catalanSigma ℓ (ProPath.galK yPt yPt σGK ℓ) :=
    ProPath.galK_rel yPt yPt σGK ℓ rfl
  have hconj := hrel.tr_conj B q₀
  rw [kummerEt_conj_yc_id i n q₀, kummerEt_conj_yc_id i n _] at hconj
  have hloop1 := kummerEt_loop_chars i n q₀ (ProPath.galK yPt yPt σGK ℓ)
  have hloop2 := kummerEt_loop_chars i n q₀ ℓ
  rw [hconj] at hloop1
  have hexp : Complex.exp (2 * Real.pi * I *
      (((bBasis.proBetti (ZMod (3 ^ n)) 1 (ProPath.galK yPt yPt σGK ℓ) [i]).val : ℕ) : ℂ) /
      ((3 ^ n : ℕ) : ℂ)) =
      Complex.exp (2 * Real.pi * I *
      (((bBasis.proBetti (ZMod (3 ^ n)) 1 ℓ [i]).val : ℕ) : ℂ) / ((3 ^ n : ℕ) : ℂ)) :=
    hloop1.symm.trans hloop2
  rw [Complex.exp_eq_exp_iff_exists_int] at hexp
  obtain ⟨m, hm⟩ := hexp
  have h3ne : ((3 ^ n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (pow_ne_zero n (by decide))
  have h2pi_ne : (2 : ℂ) * Real.pi * I ≠ 0 := by simp [Real.pi_ne_zero]
  have hm_eq : (((bBasis.proBetti (ZMod (3 ^ n)) 1 (ProPath.galK yPt yPt σGK ℓ) [i]).val : ℕ) : ℂ) -
      (((bBasis.proBetti (ZMod (3 ^ n)) 1 ℓ [i]).val : ℕ) : ℂ) = (m : ℂ) * ((3 ^ n : ℕ) : ℂ) := by
    have : 2 * Real.pi * I *
        ((((bBasis.proBetti (ZMod (3 ^ n)) 1 (ProPath.galK yPt yPt σGK ℓ) [i]).val : ℕ) : ℂ) -
         (((bBasis.proBetti (ZMod (3 ^ n)) 1 ℓ [i]).val : ℕ) : ℂ)) =
        (2 * Real.pi * I) * ((m : ℂ) * ((3 ^ n : ℕ) : ℂ)) := by
      field_simp [h3ne] at hm ⊢
      linear_combination hm
    exact mul_left_cancel₀ h2pi_ne this
  have hm_int : ((bBasis.proBetti (ZMod (3 ^ n)) 1 (ProPath.galK yPt yPt σGK ℓ) [i]).val : ℤ) -
      ((bBasis.proBetti (ZMod (3 ^ n)) 1 ℓ [i]).val : ℤ) = m * (3 ^ n : ℕ) := by
    exact_mod_cast hm_eq
  have hpow_pos : (0 : ℤ) < (3 ^ n : ℕ) := by positivity
  have hlt1 : ((bBasis.proBetti (ZMod (3 ^ n)) 1 (ProPath.galK yPt yPt σGK ℓ) [i]).val : ℤ) < (3 ^ n : ℕ) :=
    Int.ofNat_lt.mpr (ZMod.val_lt _)
  have hlt2 : ((bBasis.proBetti (ZMod (3 ^ n)) 1 ℓ [i]).val : ℤ) < (3 ^ n : ℕ) :=
    Int.ofNat_lt.mpr (ZMod.val_lt _)
  have hn1 : (0 : ℤ) ≤ (bBasis.proBetti (ZMod (3 ^ n)) 1 (ProPath.galK yPt yPt σGK ℓ) [i]).val :=
    Int.natCast_nonneg _
  have hn2 : (0 : ℤ) ≤ (bBasis.proBetti (ZMod (3 ^ n)) 1 ℓ [i]).val := Int.natCast_nonneg _
  have hm0 : m = 0 := by
    have hm_le : m ≤ 0 := by nlinarith
    have hm_ge : 0 ≤ m := by nlinarith
    omega
  have hval : (bBasis.proBetti (ZMod (3 ^ n)) 1 (ProPath.galK yPt yPt σGK ℓ) [i]).val =
      (bBasis.proBetti (ZMod (3 ^ n)) 1 ℓ [i]).val := by
    have h0 : ((bBasis.proBetti (ZMod (3 ^ n)) 1 (ProPath.galK yPt yPt σGK ℓ) [i]).val : ℤ) =
        ((bBasis.proBetti (ZMod (3 ^ n)) 1 ℓ [i]).val : ℤ) := by
      rw [← sub_eq_zero, hm_int, hm0]; simp
    exact_mod_cast h0
  exact (ZMod.val_injective (3 ^ n)) hval

/-! ## Group-like weight-2 identities and power formula for `σGK ^ k` -/

def C_comm : TWords ℤ_[3] Bool 2 :=
  Series.W [false, true] - Series.W [true, false]

def c_cocycle : ℤ_[3] :=
  (bBasis.proBetti ℤ_[3] 2 δ) [false, true]

lemma twords2_mul_word1 {R : Type*} [CommRing R] (a b : TWords R Bool 2) (x : Bool) :
    (a * b) [x] = a [] * b [x] + a [x] * b [] := by
  rw [Series.mul_apply _ _ (by simp), Series.sum_splits_cons, Series.splits_nil]
  simp

lemma twords2_mul_word2 {R : Type*} [CommRing R] (a b : TWords R Bool 2) (x y : Bool) :
    (a * b) [x, y] = a [] * b [x, y] + a [x] * b [y] + a [x, y] * b [] := by
  rw [Series.mul_apply _ _ (by simp), Series.sum_splits_cons, Series.sum_splits_cons,
    Series.splits_nil]
  simp; ring

def IsGroupLike2 (s : TWords ℤ_[3] Bool 2) : Prop :=
  s [] = 1 ∧
  (∀ i : Bool, 2 * s [i, i] = s [i] ^ 2 - s [i]) ∧
  s [false, true] + s [true, false] = s [false] * s [true]

lemma isGroupLike2_one : IsGroupLike2 1 := by
  refine ⟨by simp, fun i => ?_, ?_⟩
  · simp [Series.one_apply]
  · simp [Series.one_apply]

lemma isGroupLike2_magnus_of (j : Bool) :
    IsGroupLike2 (Series.magnus ℤ_[3] (.fin 2) (FreeGroup.of j)) := by
  rw [Series.magnus_of]
  refine ⟨by simp, fun i => ?_, ?_⟩
  · simp [Series.one_apply, Series.X_apply]
  · simp [Series.one_apply, Series.X_apply]

lemma isGroupLike2_mul {s t : TWords ℤ_[3] Bool 2}
    (hs : IsGroupLike2 s) (ht : IsGroupLike2 t) : IsGroupLike2 (s * t) := by
  refine ⟨by simp [hs.1, ht.1], fun i => ?_, ?_⟩
  · rw [twords2_mul_word2, twords2_mul_word1, hs.1, ht.1]
    have hsi := hs.2.1 i
    have hti := ht.2.1 i
    linear_combination hsi + hti
  · rw [twords2_mul_word2, twords2_mul_word2, twords2_mul_word1, twords2_mul_word1, hs.1, ht.1]
    linear_combination hs.2.2 + ht.2.2

lemma isGroupLike2_inv {s : TWords ℤ_[3] Bool 2}
    (hs : IsGroupLike2 s) : IsGroupLike2 (Ring.inverse s) := by
  have hunit : IsUnit s := isUnit_of_aug_one hs.1
  have hprod : s * Ring.inverse s = 1 := Ring.mul_inverse_cancel s hunit
  have h1 : Ring.inverse s [] = 1 := by
    have := congrArg (fun f : TWords ℤ_[3] Bool 2 => f []) hprod
    simpa [hs.1] using this
  have h1_neg (i : Bool) : Ring.inverse s [i] = -s [i] := by
    have := congrArg (fun f : TWords ℤ_[3] Bool 2 => f [i]) hprod
    rw [twords2_mul_word1, hs.1, h1, show (1 : TWords ℤ_[3] Bool 2) [i] = 0 from by
      simp [Series.one_apply]] at this
    exact eq_neg_of_add_eq_zero_left (by linear_combination this)
  have h2_eq (a b : Bool) : Ring.inverse s [a, b] = s [a] * s [b] - s [a, b] := by
    have := congrArg (fun f : TWords ℤ_[3] Bool 2 => f [a, b]) hprod
    rw [twords2_mul_word2, hs.1, h1, h1_neg, show (1 : TWords ℤ_[3] Bool 2) [a, b] = 0 from by
      simp [Series.one_apply]] at this
    exact eq_sub_iff_add_eq.mpr (by linear_combination this)
  refine ⟨h1, fun i => ?_, ?_⟩
  · rw [h2_eq i i, h1_neg i]
    linear_combination -hs.2.1 i
  · rw [h2_eq false true, h2_eq true false, h1_neg false, h1_neg true]
    linear_combination -hs.2.2

theorem isGroupLike2_proBetti (p : ProPath yc yc) :
    IsGroupLike2 (bBasis.proBetti ℤ_[3] 2 p) := by
  induction p using ProPath.induction with
  | closed =>
    have hnil : IsClosed {q : ProPath yc yc | (bBasis.proBetti ℤ_[3] 2 q) [] = 1} :=
      isClosed_eq ((Series.continuous_get []).comp bBasis.continuous_proBetti) continuous_const
    have hsq (i : Bool) : IsClosed {q : ProPath yc yc |
        2 * (bBasis.proBetti ℤ_[3] 2 q) [i, i] =
        (bBasis.proBetti ℤ_[3] 2 q) [i] ^ 2 - (bBasis.proBetti ℤ_[3] 2 q) [i]} :=
      isClosed_eq
        (continuous_const.mul ((Series.continuous_get [i, i]).comp bBasis.continuous_proBetti))
        ((((Series.continuous_get [i]).comp bBasis.continuous_proBetti).pow 2).sub
          ((Series.continuous_get [i]).comp bBasis.continuous_proBetti))
    have hft : IsClosed {q : ProPath yc yc |
        (bBasis.proBetti ℤ_[3] 2 q) [false, true] + (bBasis.proBetti ℤ_[3] 2 q) [true, false] =
        (bBasis.proBetti ℤ_[3] 2 q) [false] * (bBasis.proBetti ℤ_[3] 2 q) [true]} :=
      isClosed_eq
        (((Series.continuous_get [false, true]).comp bBasis.continuous_proBetti).add
          ((Series.continuous_get [true, false]).comp bBasis.continuous_proBetti))
        (((Series.continuous_get [false]).comp bBasis.continuous_proBetti).mul
          ((Series.continuous_get [true]).comp bBasis.continuous_proBetti))
    have hset : {q : ProPath yc yc | IsGroupLike2 (bBasis.proBetti ℤ_[3] 2 q)} =
        {q : ProPath yc yc | (bBasis.proBetti ℤ_[3] 2 q) [] = 1} ∩
          ({q : ProPath yc yc | 2 * (bBasis.proBetti ℤ_[3] 2 q) [false, false] =
            (bBasis.proBetti ℤ_[3] 2 q) [false] ^ 2 - (bBasis.proBetti ℤ_[3] 2 q) [false]} ∩
          ({q : ProPath yc yc | 2 * (bBasis.proBetti ℤ_[3] 2 q) [true, true] =
            (bBasis.proBetti ℤ_[3] 2 q) [true] ^ 2 - (bBasis.proBetti ℤ_[3] 2 q) [true]} ∩
          {q : ProPath yc yc | (bBasis.proBetti ℤ_[3] 2 q) [false, true] +
            (bBasis.proBetti ℤ_[3] 2 q) [true, false] =
            (bBasis.proBetti ℤ_[3] 2 q) [false] * (bBasis.proBetti ℤ_[3] 2 q) [true]})) := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, IsGroupLike2, Bool.forall_bool, and_assoc]
    rw [hset]
    exact hnil.inter ((hsq false).inter ((hsq true).inter hft))
  | of γ =>
    rw [PathBasis.proBetti_of]
    change IsGroupLike2 (Series.magnus ℤ_[3] (.fin 2) (bBasis.equiv γ))
    induction (bBasis.equiv γ) using FreeGroup.induction_on with
    | one => simpa using isGroupLike2_one
    | of x => exact isGroupLike2_magnus_of x
    | inv_of x =>
      have hinv_eq : Series.magnus ℤ_[3] (.fin 2) (FreeGroup.of x)⁻¹ =
          Ring.inverse (Series.magnus ℤ_[3] (.fin 2) (FreeGroup.of x)) :=
        (isUnit_of_aug_one (isGroupLike2_magnus_of x).1).mul_left_cancel (by
          rw [← map_mul, mul_inv_cancel, map_one]
          exact (Ring.mul_inverse_cancel _ (isUnit_of_aug_one (isGroupLike2_magnus_of x).1)).symm)
      rw [hinv_eq]
      exact isGroupLike2_inv (isGroupLike2_magnus_of x)
    | mul x y hx hy =>
      rw [map_mul]
      exact isGroupLike2_mul hx hy

theorem proBetti_δ : bBasis.proBetti ℤ_[3] 2 δ = 1 + c_cocycle • C_comm := by
  have hg := isGroupLike2_proBetti δ
  have hf0 := δ_weight1_zero false
  have ht0 := δ_weight1_zero true
  have hii (i : Bool) : (bBasis.proBetti ℤ_[3] 2 δ) [i, i] = 0 := by
    have h := hg.2.1 i
    have hi : (bBasis.proBetti ℤ_[3] 2 δ) [i] = 0 := by cases i <;> assumption
    rw [hi] at h
    have h2 : (2 : ℤ_[3]) * (bBasis.proBetti ℤ_[3] 2 δ) [i, i] = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have htf : (bBasis.proBetti ℤ_[3] 2 δ) [true, false] = -c_cocycle := by
    have h := hg.2.2
    rw [hf0, ht0] at h
    dsimp [c_cocycle]
    linear_combination h
  ext l hl
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l'⟩⟩⟩
  · simp [hg.1, C_comm]
  · cases a <;> simp [hf0, ht0, C_comm]
  · cases a <;> cases b <;> simp [hii false, hii true, htf, C_comm, c_cocycle]
  · simp at hl

def comm_yc : πpath yc yc :=
  (bBasis.gen yc false).trans ((bBasis.gen yc true).trans
    ((bBasis.gen yc false).symm.trans (bBasis.gen yc true).symm))

lemma comm_series_eq {R : Type*} [CommRing R]
    {u₀ u₁ : TWords R Bool 2}
    (hu₀0 : u₀ [] = 1) (hu₀f : u₀ [false] = 1) (hu₀t : u₀ [true] = 0)
    (hu₁0 : u₁ [] = 1) (hu₁f : u₁ [false] = 0) (hu₁t : u₁ [true] = 1) :
    Ring.inverse u₁ * Ring.inverse u₀ * u₁ * u₀ =
      (1 - (Series.W [false, true] - Series.W [true, false]) : TWords R Bool 2) := by
  have hunit0 : IsUnit u₀ := isUnit_of_aug_one hu₀0
  have hunit1 : IsUnit u₁ := isUnit_of_aug_one hu₁0
  have hp0 : u₀ * Ring.inverse u₀ = 1 := Ring.mul_inverse_cancel u₀ hunit0
  have hp1 : u₁ * Ring.inverse u₁ = 1 := Ring.mul_inverse_cancel u₁ hunit1
  have hin : ∀ (u : TWords R Bool 2), u [] = 1 → u * Ring.inverse u = 1 →
      (Ring.inverse u) [] = 1 ∧ (∀ i : Bool, (Ring.inverse u) [i] = -u [i]) ∧
      (∀ a b : Bool, (Ring.inverse u) [a, b] = u [a] * u [b] - u [a, b]) := by
    intro u h0 hp
    have hnil : (Ring.inverse u) [] = 1 := by
      have := congrArg (fun s : TWords R Bool 2 => s []) hp
      simpa [h0] using this
    have h1 (i : Bool) : (Ring.inverse u) [i] = -u [i] := by
      have := congrArg (fun s : TWords R Bool 2 => s [i]) hp
      rw [twords2_mul_word1, h0, hnil, show (1 : TWords R Bool 2) [i] = 0 from by
        simp [Series.one_apply]] at this
      exact eq_neg_of_add_eq_zero_left (by linear_combination this)
    refine ⟨hnil, h1, fun a b => ?_⟩
    have := congrArg (fun s : TWords R Bool 2 => s [a, b]) hp
    rw [twords2_mul_word2, h0, hnil, h1, show (1 : TWords R Bool 2) [a, b] = 0 from by
      simp [Series.one_apply]] at this
    exact eq_sub_iff_add_eq.mpr (by linear_combination this)
  obtain ⟨v₀0, v₀1, v₀2⟩ := hin u₀ hu₀0 hp0
  obtain ⟨v₁0, v₁1, v₁2⟩ := hin u₁ hu₁0 hp1
  ext l hl
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l'⟩⟩⟩
  · simp [hu₀0, hu₁0, v₀0, v₁0]
  · cases a <;>
    · simp only [twords2_mul_word1, Series.mul_apply_nil, Series.sub_apply,
        Series.one_apply, Series.W_apply]
      simp [hu₀0, hu₀f, hu₀t, hu₁0, hu₁f, hu₁t, v₀0, v₀1, v₁0, v₁1]
  · cases a <;> cases b <;>
    · simp only [twords2_mul_word2, twords2_mul_word1, Series.mul_apply_nil,
        Series.sub_apply, Series.one_apply, Series.W_apply]
      (simp [hu₀0, hu₀f, hu₀t, hu₁0, hu₁f, hu₁t, v₀0, v₀1, v₀2, v₁0, v₁1, v₁2]; try ring)
  · simp at hl

theorem betti_comm_yc {R : Type*} [CommRing R] :
    bBasis.betti R 2 comm_yc =
      1 - (Series.W [false, true] - Series.W [true, false]) := by
  dsimp [comm_yc]
  rw [bBasis.betti_trans, bBasis.betti_trans, bBasis.betti_trans,
    bBasis.betti_symm, bBasis.betti_symm]
  have h := comm_series_eq (u₀ := bBasis.betti R 2 (bBasis.gen yc false))
    (u₁ := bBasis.betti R 2 (bBasis.gen yc true))
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  simpa [mul_assoc] using h

lemma proBetti_galK_comm_yc :
    bBasis.proBetti ℤ_[3] 2 (ProPath.galK yPt yPt σGK (ProPath.of comm_yc)) =
      1 - C_comm := by
  have htrans : ProPath.galK yPt yPt σGK (ProPath.of comm_yc) =
      (ProPath.galK yPt yPt σGK (ProPath.of (bBasis.gen yc false))).trans
        ((ProPath.galK yPt yPt σGK (ProPath.of (bBasis.gen yc true))).trans
          ((ProPath.galK yPt yPt σGK (ProPath.of (bBasis.gen yc false).symm)).trans
            (ProPath.galK yPt yPt σGK (ProPath.of (bBasis.gen yc true).symm)))) := by
    dsimp [comm_yc]
    simp only [ProPath.of_trans, ProPath.galK_trans]
  have hsymm (i : Bool) :
      ProPath.galK yPt yPt σGK (ProPath.of (bBasis.gen yc i).symm) =
        (ProPath.galK yPt yPt σGK (ProPath.of (bBasis.gen yc i))).symm := by
    have hrel := (ProPath.galK_rel yPt yPt σGK (ProPath.of (bBasis.gen yc i)) rfl).symm
    rw [← ProPath.of_symm] at hrel
    exact (ProPath.galK_rel yPt yPt σGK (ProPath.of (bBasis.gen yc i).symm) rfl).unique hrel
  rw [htrans, hsymm false, hsymm true]
  simp only [PathBasis.proBetti_trans, PathBasis.proBetti_symm]
  have hf0 : (bBasis.proBetti ℤ_[3] 2 (ProPath.galK yPt yPt σGK (ProPath.of (bBasis.gen yc false)))) [] = 1 :=
    bBasis.aug_proBetti (R := ℤ_[3]) (n := 2) _
  have ht0 : (bBasis.proBetti ℤ_[3] 2 (ProPath.galK yPt yPt σGK (ProPath.of (bBasis.gen yc true)))) [] = 1 :=
    bBasis.aug_proBetti (R := ℤ_[3]) (n := 2) _
  have hw (i j : Bool) :
      (bBasis.proBetti ℤ_[3] 2 (ProPath.galK yPt yPt σGK (ProPath.of (bBasis.gen yc i)))) [j] =
        if i = j then 1 else 0 := by
    rw [galK_loop_weight1, PathBasis.proBetti_of, PathBasis.betti_gen]
    simp [Series.X_apply, eq_comm]
  have h := comm_series_eq hf0 (by simpa using hw false false) (by simpa using hw false true)
    ht0 (by simpa using hw true false) (by simpa using hw true true)
  simpa [C_comm, mul_assoc] using h

theorem proBetti_galK_δ :
    bBasis.proBetti ℤ_[3] 2 (ProPath.galK yPt yPt σGK δ) = bBasis.proBetti ℤ_[3] 2 δ := by
  let M : Matrix (Word Bool 2) (Word Bool 2) ℤ_[3] :=
    (Matrix.GeneralLinearGroup.map (ZHat.proj p3) (bBasis.gal 2 yPt yPt σGK)).val
  have hact (p : ProPath yc yc) :
      M *ᵥ (bBasis.proBetti ℤ_[3] 2 p).coeff =
        (bBasis.proBetti ℤ_[3] 2 (ProPath.galK yPt yPt σGK p)).coeff :=
    bBasis.map_gal_proBetti 2 yPt yPt (ZHat.continuous_proj p3) σGK p
  have h1 : M *ᵥ (1 : TWords ℤ_[3] Bool 2).coeff = (1 : TWords ℤ_[3] Bool 2).coeff := by
    have := hact (.refl yc)
    have hrefl : ProPath.galK yPt yPt σGK (.refl yc) = .refl yc :=
      (ProPath.galK_rel yPt yPt σGK (.refl yc) rfl).unique (.refl conj_yc)
    simpa [hrefl] using this
  have h1C : M *ᵥ (1 - C_comm).coeff = (1 - C_comm).coeff := by
    have h2 := hact (.of comm_yc)
    rw [PathBasis.proBetti_of, betti_comm_yc, proBetti_galK_comm_yc] at h2
    exact h2
  have hC : M *ᵥ C_comm.coeff = C_comm.coeff := by
    have hsum : (1 - C_comm : TWords ℤ_[3] Bool 2).coeff =
        (1 : TWords ℤ_[3] Bool 2).coeff - C_comm.coeff := rfl
    rw [hsum, Matrix.mulVec_sub, h1] at h1C
    ext w
    have hw := congrFun h1C w
    dsimp at hw
    linear_combination -hw
  apply Series.coeff_injective
  rw [← hact δ, proBetti_δ]
  have hcoeff : (1 + c_cocycle • C_comm : TWords ℤ_[3] Bool 2).coeff =
      (1 : TWords ℤ_[3] Bool 2).coeff + c_cocycle • C_comm.coeff := rfl
  rw [hcoeff, Matrix.mulVec_add, Matrix.mulVec_smul, h1, hC]

theorem proBetti_galK_pow (k : ℕ) :
    bBasis.proBetti ℤ_[3] 2 (ProPath.galK xPt yPt (σGK ^ k) (ProPath.of gammaPath)) =
      bBasis.proBetti ℤ_[3] 2 (ProPath.of gammaPath) + ((k : ℤ_[3]) * c_cocycle) • C_comm := by
  let M : Matrix (Word Bool 2) (Word Bool 2) ℤ_[3] :=
    (Matrix.GeneralLinearGroup.map (ZHat.proj p3) (bBasis.gal 2 yPt yPt σGK)).val
  have hact1 (q : ProPath yc yc) :
      M *ᵥ (bBasis.proBetti ℤ_[3] 2 q).coeff =
        (bBasis.proBetti ℤ_[3] 2 (ProPath.galK yPt yPt σGK q)).coeff :=
    bBasis.map_gal_proBetti 2 yPt yPt (ZHat.continuous_proj p3) σGK q
  have h1 : M *ᵥ (1 : TWords ℤ_[3] Bool 2).coeff = (1 : TWords ℤ_[3] Bool 2).coeff := by
    have hrefl : ProPath.galK yPt yPt σGK (.refl yc) = .refl yc :=
      (ProPath.galK_rel yPt yPt σGK (.refl yc) rfl).unique (.refl conj_yc)
    simpa [hrefl] using hact1 (.refl yc)
  have h1C : M *ᵥ (1 - C_comm).coeff = (1 - C_comm).coeff := by
    have h2 := hact1 (.of comm_yc)
    rw [PathBasis.proBetti_of, betti_comm_yc, proBetti_galK_comm_yc] at h2
    exact h2
  have hC : M *ᵥ C_comm.coeff = C_comm.coeff := by
    have hsum : (1 - C_comm : TWords ℤ_[3] Bool 2).coeff =
        (1 : TWords ℤ_[3] Bool 2).coeff - C_comm.coeff := rfl
    rw [hsum, Matrix.mulVec_sub, h1] at h1C
    ext w
    have hw := congrFun h1C w
    dsimp at hw
    linear_combination -hw
  have hδ_pow (m : ℕ) :
      bBasis.proBetti ℤ_[3] 2 (ProPath.galK yPt yPt (σGK ^ m) δ) = 1 + c_cocycle • C_comm := by
    apply Series.coeff_injective
    have hmk : (Matrix.GeneralLinearGroup.map (ZHat.proj p3) (bBasis.gal 2 yPt yPt (σGK ^ m))).val =
        M ^ m := by
      simp [M, map_pow]
    rw [← bBasis.map_gal_proBetti 2 yPt yPt (ZHat.continuous_proj p3) (σGK ^ m) δ, hmk, proBetti_δ]
    clear hmk
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ihm]
      have hcoeff : (1 + c_cocycle • C_comm : TWords ℤ_[3] Bool 2).coeff =
          (1 : TWords ℤ_[3] Bool 2).coeff + c_cocycle • C_comm.coeff := rfl
      rw [hcoeff, Matrix.mulVec_add, Matrix.mulVec_smul, h1, hC]
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow : σGK ^ (k + 1) = σGK ^ k * σGK := pow_succ σGK k
    rw [hpow, ProPath.galK_mul]
    have hstep : ProPath.galK xPt yPt σGK (ProPath.of gammaPath) = (ProPath.of gammaPath).trans δ := by
      dsimp [δ]
      rw [← ProPath.trans_assoc, ProPath.trans_symm, ProPath.refl_trans]
    rw [hstep, ProPath.galK_trans, PathBasis.proBetti_trans, ih, hδ_pow k]
    have hC_ord : C_comm.OrderGE 2 := by
      intro l hl
      rcases l with _ | ⟨a, _ | ⟨b, l'⟩⟩
      · simp [C_comm]
      · simp [C_comm]
      · simp at hl
    have hs_nil : (bBasis.proBetti ℤ_[3] 2 (ProPath.of gammaPath)) [] = 1 :=
      bBasis.aug_proBetti (R := ℤ_[3]) (n := 2) _
    have hC_mul : C_comm * bBasis.proBetti ℤ_[3] 2 (ProPath.of gammaPath) = C_comm := by
      ext l hl
      rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l'⟩⟩⟩
      · simp [hC_ord [] (by simp)]
      · rw [twords2_mul_word1, hC_ord [] (by simp), hC_ord [a] (by simp)]
        simp
      · rw [twords2_mul_word2, hs_nil, hC_ord [] (by simp), hC_ord [a] (by simp)]
        ring
      · simp at hl
    have hC_sq : C_comm * C_comm = 0 :=
      (hC_ord.mul hC_ord).eq_zero (by simp)
    rw [add_mul, mul_add, mul_add, one_mul, one_mul, smul_mul_assoc, hC_mul,
      smul_mul_assoc, mul_smul_comm, smul_smul, hC_sq, smul_zero, add_zero, add_assoc, ← add_smul]
    congr 2
    push_cast
    ring

/-! ## Degree-27 Heisenberg cover and nontriviality of `c_cocycle` -/

def heisE1 : EtRoot line.R :=
  ⟨3, by decide, (poleUnit poles false).val, (poleUnit poles false).isUnit,
    isUnit_natCast_line 3 (by decide)⟩

abbrev HeisA1 := heisE1.Alg

def u1 : HeisA1 := heisE1.root

lemma u1_pow_three : u1 ^ 3 = algebraMap line.R HeisA1 (poleUnit poles false).val :=
  heisE1.root_pow

def heisE2 : EtRoot HeisA1 :=
  ⟨3, by decide, algebraMap line.R HeisA1 (-(poleUnit poles true).val),
    (poleUnit poles true).isUnit.neg.map _,
    by simpa only [map_natCast] using (isUnit_natCast_line 3 (by decide)).map (algebraMap line.R HeisA1)⟩

abbrev HeisA2 := heisE2.Alg

def v2 : HeisA2 := heisE2.root

section HeisTower

local instance instEtaleLineA2 : Algebra.Etale line.R HeisA2 :=
  Algebra.Etale.comp line.R HeisA1 HeisA2

local instance instFiniteLineA2 : Module.Finite line.R HeisA2 :=
  Module.Finite.trans HeisA1 HeisA2

def u2 : HeisA2 := algebraMap HeisA1 HeisA2 u1

lemma u2_pow_add_v2_pow : u2 ^ 3 + v2 ^ 3 = 1 := by
  have hu : u2 ^ 3 = algebraMap line.R HeisA2 (poleUnit poles false).val := by
    dsimp [u2]
    rw [← map_pow, u1_pow_three]
    rfl
  have hv : v2 ^ 3 = algebraMap line.R HeisA2 (-(poleUnit poles true).val) := by
    change heisE2.root ^ heisE2.n = _
    rw [heisE2.root_pow]
    rfl
  rw [hu, hv, ← map_add, poleUnit_val, poleUnit_val, poles_false, poles_true, map_zero, map_one]
  simp

lemma zeta3_fact_A2 :
    (1 - u2) * ((1 - algebraMap K0 HeisA2 zeta3K0 * u2) *
      (1 - algebraMap K0 HeisA2 zeta3K0 ^ 2 * u2)) = v2 ^ 3 := by
  let ζ : HeisA2 := algebraMap K0 HeisA2 zeta3K0
  have hζ2 : ζ ^ 2 + ζ + 1 = 0 := by
    dsimp [ζ]
    rw [← map_pow, ← map_add, ← map_one (algebraMap K0 HeisA2), ← map_add, zeta3K0_sq_add, map_zero]
  have hζ3 : ζ ^ 3 = 1 := by
    dsimp [ζ]; rw [← map_pow, zeta3K0_cubed, map_one]
  have hζp : ζ + ζ ^ 2 + ζ ^ 3 = 0 := by
    rw [show ζ + ζ ^ 2 = -1 by linear_combination hζ2, hζ3]
    ring
  have hexp : (1 - u2) * ((1 - ζ * u2) * (1 - ζ ^ 2 * u2)) =
      1 - (1 + ζ + ζ ^ 2) * u2 + (ζ + ζ ^ 2 + ζ ^ 3) * u2 ^ 2 - ζ ^ 3 * u2 ^ 3 := by ring
  have hv3 : v2 ^ 3 = 1 - u2 ^ 3 := by
    rw [← u2_pow_add_v2_pow]
    ring
  change (1 - u2) * ((1 - ζ * u2) * (1 - ζ ^ 2 * u2)) = v2 ^ 3
  rw [hexp, show (1 + ζ + ζ ^ 2) = 0 by linear_combination hζ2, hζp, hζ3, hv3]
  ring

lemma isUnit_v2 : IsUnit v2 := by
  have hv3 : IsUnit (v2 ^ 3) := by
    rw [show v2 ^ 3 = algebraMap HeisA1 HeisA2 heisE2.t from heisE2.root_pow]
    exact heisE2.t_unit.map (algebraMap HeisA1 HeisA2)
  exact isUnit_of_mul_isUnit_left (by rw [← pow_succ']; exact hv3)

lemma isUnit_one_sub_zeta3_u2 : IsUnit (1 - algebraMap K0 HeisA2 zeta3K0 * u2) := by
  have hv3 : IsUnit (v2 ^ 3) := isUnit_v2.pow 3
  rw [← zeta3_fact_A2] at hv3
  exact isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_right hv3)

lemma isUnit_one_sub_zeta3_sq_u2 : IsUnit (1 - algebraMap K0 HeisA2 zeta3K0 ^ 2 * u2) := by
  have hv3 : IsUnit (v2 ^ 3) := isUnit_v2.pow 3
  rw [← zeta3_fact_A2] at hv3
  exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_right hv3)

def heisBaseUnit : HeisA2ˣ :=
  isUnit_one_sub_zeta3_u2.unit * (isUnit_one_sub_zeta3_sq_u2.unit)⁻¹

def heisE3 : EtRoot HeisA2 :=
  ⟨3, by decide, heisBaseUnit.val, heisBaseUnit.isUnit,
    by simpa only [map_natCast] using (isUnit_natCast_line 3 (by decide)).map (algebraMap line.R HeisA2)⟩

abbrev HeisB := heisE3.Alg

instance instEtaleLineB : Algebra.Etale line.R HeisB :=
  Algebra.Etale.comp line.R HeisA2 HeisB

instance instFiniteLineB : Module.Finite line.R HeisB :=
  Module.Finite.trans HeisA2 HeisB

abbrev heisEt : FinEt K0 line.R := FinEt.of K0 line.R HeisB

def uB : HeisB := algebraMap HeisA2 HeisB u2
def vB : HeisB := algebraMap HeisA2 HeisB v2
def wB : HeisB := heisE3.root

lemma zeta3B_sq_add :
    algebraMap K0 HeisB zeta3K0 ^ 2 + algebraMap K0 HeisB zeta3K0 + 1 = 0 := by
  rw [← map_pow, ← map_add, ← map_one (algebraMap K0 HeisB), ← map_add, zeta3K0_sq_add, map_zero]

lemma zeta3B_cubed : algebraMap K0 HeisB zeta3K0 ^ 3 = 1 := by
  rw [← map_pow, zeta3K0_cubed, map_one]

lemma uB_pow_three : uB ^ 3 = algebraMap line.R HeisB (poleUnit poles false).val := by
  dsimp [uB, u2]
  rw [← map_pow, ← map_pow, u1_pow_three]
  rfl

lemma vB_pow_three : vB ^ 3 = algebraMap line.R HeisB (-(poleUnit poles true).val) := by
  dsimp [vB]
  rw [← map_pow]
  change algebraMap HeisA2 HeisB (heisE2.root ^ heisE2.n) = _
  rw [heisE2.root_pow]
  rfl

lemma uB_pow_add_vB_pow : uB ^ 3 + vB ^ 3 = 1 := by
  have h := congrArg (algebraMap HeisA2 HeisB) u2_pow_add_v2_pow
  simpa [uB, vB] using h

lemma isUnit_vB : IsUnit vB := isUnit_v2.map (algebraMap HeisA2 HeisB)

lemma zeta3_fact_B :
    (1 - uB) * ((1 - algebraMap K0 HeisB zeta3K0 * uB) *
      (1 - algebraMap K0 HeisB zeta3K0 ^ 2 * uB)) = vB ^ 3 := by
  have h := congrArg (algebraMap HeisA2 HeisB) zeta3_fact_A2
  simp only [map_mul, map_sub, map_one, map_pow] at h
  have hζ : algebraMap HeisA2 HeisB (algebraMap K0 HeisA2 zeta3K0) = algebraMap K0 HeisB zeta3K0 :=
    (IsScalarTower.algebraMap_apply K0 HeisA2 HeisB zeta3K0).symm
  rw [hζ] at h
  exact h

lemma wB_pow_three :
    wB ^ 3 * (1 - algebraMap K0 HeisB zeta3K0 ^ 2 * uB) =
      1 - algebraMap K0 HeisB zeta3K0 * uB := by
  have hw : wB ^ 3 = algebraMap HeisA2 HeisB heisBaseUnit.val := heisE3.root_pow
  rw [hw]
  have hA2 : heisBaseUnit.val * (1 - algebraMap K0 HeisA2 zeta3K0 ^ 2 * u2) =
      1 - algebraMap K0 HeisA2 zeta3K0 * u2 := by
    dsimp [heisBaseUnit]
    change isUnit_one_sub_zeta3_u2.unit.val * (isUnit_one_sub_zeta3_sq_u2.unit⁻¹).val *
      isUnit_one_sub_zeta3_sq_u2.unit.val = _
    rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
    rfl
  have hB := congrArg (algebraMap HeisA2 HeisB) hA2
  simp only [map_mul, map_sub, map_one, map_pow] at hB
  have hζ : algebraMap HeisA2 HeisB (algebraMap K0 HeisA2 zeta3K0) = algebraMap K0 HeisB zeta3K0 :=
    (IsScalarTower.algebraMap_apply K0 HeisA2 HeisB zeta3K0).symm
  rw [hζ] at hB
  exact hB

lemma B_algHom_ext {S : Type*} [CommRing S] [Algebra line.R S]
    {g₁ g₂ : HeisB →ₐ[line.R] S}
    (hu : g₁ uB = g₂ uB) (hv : g₁ vB = g₂ vB) (hw : g₁ wB = g₂ wB) : g₁ = g₂ := by
  apply AlgHom.coe_ringHom_injective
  apply AdjoinRoot.ringHom_ext _ (show g₁ heisE3.root = g₂ heisE3.root from hw)
  apply AdjoinRoot.ringHom_ext _ (show (g₁.toRingHom.comp (algebraMap HeisA2 HeisB)) heisE2.root =
    (g₂.toRingHom.comp (algebraMap HeisA2 HeisB)) heisE2.root from hv)
  apply AdjoinRoot.ringHom_ext _
    (show ((g₁.toRingHom.comp (algebraMap HeisA2 HeisB)).comp (algebraMap HeisA1 HeisA2)) heisE1.root =
      ((g₂.toRingHom.comp (algebraMap HeisA2 HeisB)).comp (algebraMap HeisA1 HeisA2)) heisE1.root from hu)
  ext r
  change g₁ (algebraMap line.R HeisB r) = g₂ (algebraMap line.R HeisB r)
  exact (g₁.commutes r).trans (g₂.commutes r).symm

def liftA1 {S : Type*} [CommRing S] [Algebra line.R S] (a : S)
    (ha : a ^ 3 = algebraMap line.R S (poleUnit poles false).val) :
    HeisA1 →ₐ[line.R] S where
  toRingHom := AdjoinRoot.lift (algebraMap line.R S) a (by
    change Polynomial.eval₂ (algebraMap line.R S) a (Polynomial.X ^ 3 - Polynomial.C (poleUnit poles false).val) = 0
    simp [ha])
  commutes' r := AdjoinRoot.lift_of _

lemma liftA1_u1 {S : Type*} [CommRing S] [Algebra line.R S] (a : S)
    (ha : a ^ 3 = algebraMap line.R S (poleUnit poles false).val) :
    liftA1 a ha u1 = a := by
  change (liftA1 a ha).toRingHom (AdjoinRoot.root heisE1.poly) = a
  dsimp only [liftA1]
  exact AdjoinRoot.lift_root _

def liftA2 {S : Type*} [CommRing S] [Algebra line.R S]
    (f₁ : HeisA1 →ₐ[line.R] S) (b : S)
    (hb : b ^ 3 = f₁ (algebraMap line.R HeisA1 (-(poleUnit poles true).val))) :
    HeisA2 →ₐ[line.R] S where
  toRingHom := AdjoinRoot.lift f₁.toRingHom b (by
    dsimp [EtRoot.poly, heisE2]
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
    exact sub_eq_zero.mpr (by rw [hb]; rfl))
  commutes' r := by
    change AdjoinRoot.lift f₁.toRingHom b _ (algebraMap HeisA1 HeisA2 (algebraMap line.R HeisA1 r)) = _
    rw [show algebraMap HeisA1 HeisA2 = AdjoinRoot.of heisE2.poly from rfl, AdjoinRoot.lift_of]
    exact f₁.commutes r

lemma liftA2_algebraMap {S : Type*} [CommRing S] [Algebra line.R S]
    (f₁ : HeisA1 →ₐ[line.R] S) (b : S) (hb) (x : HeisA1) :
    liftA2 f₁ b hb (algebraMap HeisA1 HeisA2 x) = f₁ x := by
  change (liftA2 f₁ b hb).toRingHom (AdjoinRoot.of heisE2.poly x) = f₁ x
  dsimp only [liftA2]
  exact AdjoinRoot.lift_of _

lemma liftA2_v2 {S : Type*} [CommRing S] [Algebra line.R S]
    (f₁ : HeisA1 →ₐ[line.R] S) (b : S) (hb) :
    liftA2 f₁ b hb v2 = b := by
  change (liftA2 f₁ b hb).toRingHom (AdjoinRoot.root heisE2.poly) = b
  dsimp only [liftA2]
  exact AdjoinRoot.lift_root _

def liftB {S : Type*} [CommRing S] [Algebra line.R S]
    (f₂ : HeisA2 →ₐ[line.R] S) (c : S) (hc : c ^ 3 = f₂ heisBaseUnit.val) :
    HeisB →ₐ[line.R] S where
  toRingHom := AdjoinRoot.lift f₂.toRingHom c (by
    dsimp [EtRoot.poly, heisE3]
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
    exact sub_eq_zero.mpr (by rw [hc]; rfl))
  commutes' r := by
    change AdjoinRoot.lift f₂.toRingHom c _ (algebraMap HeisA2 HeisB (algebraMap line.R HeisA2 r)) = _
    rw [show algebraMap HeisA2 HeisB = AdjoinRoot.of heisE3.poly from rfl, AdjoinRoot.lift_of]
    exact f₂.commutes r

lemma liftB_algebraMap {S : Type*} [CommRing S] [Algebra line.R S]
    (f₂ : HeisA2 →ₐ[line.R] S) (c : S) (hc) (x : HeisA2) :
    liftB f₂ c hc (algebraMap HeisA2 HeisB x) = f₂ x := by
  change (liftB f₂ c hc).toRingHom (AdjoinRoot.of heisE3.poly x) = f₂ x
  dsimp only [liftB]
  exact AdjoinRoot.lift_of _

lemma liftB_uB {S : Type*} [CommRing S] [Algebra line.R S]
    (f₁ : HeisA1 →ₐ[line.R] S) (b : S) (hb) (c : S) (hc) :
    liftB (liftA2 f₁ b hb) c hc uB = f₁ u1 := by
  dsimp only [uB, u2]
  rw [liftB_algebraMap, liftA2_algebraMap]

lemma liftB_vB {S : Type*} [CommRing S] [Algebra line.R S]
    (f₁ : HeisA1 →ₐ[line.R] S) (b : S) (hb) (c : S) (hc) :
    liftB (liftA2 f₁ b hb) c hc vB = b := by
  dsimp only [vB]
  rw [liftB_algebraMap, liftA2_v2]

lemma liftB_wB {S : Type*} [CommRing S] [Algebra line.R S]
    (f₂ : HeisA2 →ₐ[line.R] S) (c : S) (hc) :
    liftB f₂ c hc wB = c := by
  change (liftB f₂ c hc).toRingHom (AdjoinRoot.root heisE3.poly) = c
  dsimp only [liftB]
  exact AdjoinRoot.lift_root _

def X_hom : HeisB →ₐ[line.R] HeisB :=
  let ζ1 : HeisA1 := algebraMap K0 HeisA1 zeta3K0
  have hζ1 : ζ1 ^ 3 = 1 := by
    dsimp [ζ1]
    rw [← map_pow, zeta3K0_cubed, map_one]
  have hu1 : (ζ1 * u1) ^ 3 = algebraMap line.R HeisA1 (poleUnit poles false).val := by
    rw [mul_pow, hζ1, one_mul, u1_pow_three]
  let f1 : HeisA1 →ₐ[line.R] HeisB :=
    (IsScalarTower.toAlgHom line.R HeisA2 HeisB).comp
      ((IsScalarTower.toAlgHom line.R HeisA1 HeisA2).comp (liftA1 (ζ1 * u1) hu1))
  have hf1_u : f1 u1 = algebraMap K0 HeisB zeta3K0 * uB := by
    change algebraMap HeisA2 HeisB (algebraMap HeisA1 HeisA2 (liftA1 (ζ1 * u1) hu1 u1)) = _
    rw [liftA1_u1, map_mul, map_mul]
    have hζ : algebraMap HeisA2 HeisB (algebraMap HeisA1 HeisA2 ζ1) = algebraMap K0 HeisB zeta3K0 := by
      change algebraMap HeisA2 HeisB (algebraMap HeisA1 HeisA2 (algebraMap K0 HeisA1 zeta3K0)) = _
      rw [← IsScalarTower.algebraMap_apply K0 HeisA1 HeisA2,
        ← IsScalarTower.algebraMap_apply K0 HeisA2 HeisB]
    rw [hζ]
    rfl
  have hf1_line (r : line.R) : f1 (algebraMap line.R HeisA1 r) = algebraMap line.R HeisB r :=
    f1.commutes r
  let f2 : HeisA2 →ₐ[line.R] HeisB :=
    liftA2 f1 vB (by rw [hf1_line]; exact vB_pow_three)
  let cX : HeisB := (1 - algebraMap K0 HeisB zeta3K0 ^ 2 * uB) * isUnit_vB.unit⁻¹.val * wB
  have hcX : cX ^ 3 = f2 heisBaseUnit.val := by
    have hmul : (1 - uB) * ((1 - algebraMap K0 HeisB zeta3K0 * uB) *
        (1 - algebraMap K0 HeisB zeta3K0 ^ 2 * uB)) = vB ^ 3 := zeta3_fact_B
    have h1mu : IsUnit (1 - uB) :=
      isUnit_of_mul_isUnit_left (by rw [hmul]; exact isUnit_vB.pow 3)
    have hf2_u : f2 u2 = algebraMap K0 HeisB zeta3K0 * uB := by
      dsimp only [f2, u2]
      rw [liftA2_algebraMap]
      exact hf1_u
    have hf2_ζ : f2 (algebraMap K0 HeisA2 zeta3K0) = algebraMap K0 HeisB zeta3K0 := by
      change f2 (algebraMap line.R HeisA2 (algebraMap K0 line.R zeta3K0)) = _
      rw [f2.commutes]; rfl
    have hf2_base : f2 heisBaseUnit.val * (1 - uB) = 1 - algebraMap K0 HeisB zeta3K0 ^ 2 * uB := by
      have hA2 : heisBaseUnit.val * (1 - algebraMap K0 HeisA2 zeta3K0 ^ 2 * u2) =
          1 - algebraMap K0 HeisA2 zeta3K0 * u2 := by
        dsimp [heisBaseUnit]
        change isUnit_one_sub_zeta3_u2.unit.val * (isUnit_one_sub_zeta3_sq_u2.unit⁻¹).val *
          isUnit_one_sub_zeta3_sq_u2.unit.val = _
        rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]; rfl
      have hmap := congrArg f2 hA2
      simp only [map_mul, map_sub, map_one, map_pow, hf2_u, hf2_ζ] at hmap
      have hζ3 : algebraMap K0 HeisB zeta3K0 ^ 2 * (algebraMap K0 HeisB zeta3K0 * uB) = uB := by
        calc algebraMap K0 HeisB zeta3K0 ^ 2 * (algebraMap K0 HeisB zeta3K0 * uB)
            = algebraMap K0 HeisB zeta3K0 ^ 3 * uB := by ring
          _ = uB := by rw [zeta3B_cubed, one_mul]
      have hζ12 : algebraMap K0 HeisB zeta3K0 * (algebraMap K0 HeisB zeta3K0 * uB) =
          algebraMap K0 HeisB zeta3K0 ^ 2 * uB := by ring
      rw [hζ3, hζ12] at hmap
      exact hmap
    have hcX3 : cX ^ 3 * vB ^ 3 = (1 - algebraMap K0 HeisB zeta3K0 ^ 2 * uB) ^ 3 * wB ^ 3 := by
      dsimp [cX]
      have hvi : isUnit_vB.unit⁻¹.val * vB = 1 := isUnit_vB.unit.inv_mul
      calc ((1 - algebraMap K0 HeisB zeta3K0 ^ 2 * uB) * isUnit_vB.unit⁻¹.val * wB) ^ 3 * vB ^ 3
          = (1 - algebraMap K0 HeisB zeta3K0 ^ 2 * uB) ^ 3 * wB ^ 3 *
            (isUnit_vB.unit⁻¹.val * vB) ^ 3 := by ring
        _ = (1 - algebraMap K0 HeisB zeta3K0 ^ 2 * uB) ^ 3 * wB ^ 3 := by rw [hvi]; simp
    have hkey : cX ^ 3 * (1 - uB) * vB ^ 3 = f2 heisBaseUnit.val * (1 - uB) * vB ^ 3 := by
      calc cX ^ 3 * (1 - uB) * vB ^ 3
          = (cX ^ 3 * vB ^ 3) * (1 - uB) := by ring
        _ = (1 - algebraMap K0 HeisB zeta3K0 ^ 2 * uB) ^ 3 * wB ^ 3 * (1 - uB) := by rw [hcX3]
        _ = (1 - algebraMap K0 HeisB zeta3K0 ^ 2 * uB) ^ 2 *
            (wB ^ 3 * (1 - algebraMap K0 HeisB zeta3K0 ^ 2 * uB)) * (1 - uB) := by ring
        _ = (1 - algebraMap K0 HeisB zeta3K0 ^ 2 * uB) ^ 2 *
            (1 - algebraMap K0 HeisB zeta3K0 * uB) * (1 - uB) := by rw [wB_pow_three]
        _ = (1 - algebraMap K0 HeisB zeta3K0 ^ 2 * uB) *
            ((1 - uB) * ((1 - algebraMap K0 HeisB zeta3K0 * uB) *
              (1 - algebraMap K0 HeisB zeta3K0 ^ 2 * uB))) := by ring
        _ = (1 - algebraMap K0 HeisB zeta3K0 ^ 2 * uB) * vB ^ 3 := by rw [hmul]
        _ = f2 heisBaseUnit.val * (1 - uB) * vB ^ 3 := by rw [← hf2_base]
    exact h1mu.mul_right_cancel ((isUnit_vB.pow 3).mul_right_cancel hkey)
  liftB f2 cX hcX

def Y_hom : HeisB →ₐ[line.R] HeisB :=
  let f1 : HeisA1 →ₐ[line.R] HeisB := IsScalarTower.toAlgHom line.R HeisA1 HeisB
  let ζB := algebraMap K0 HeisB zeta3K0
  have hvY : (ζB * vB) ^ 3 = f1 (algebraMap line.R HeisA1 (-(poleUnit poles true).val)) := by
    rw [mul_pow, zeta3B_cubed, one_mul, f1.commutes]
    exact vB_pow_three
  let f2 : HeisA2 →ₐ[line.R] HeisB := liftA2 f1 (ζB * vB) hvY
  have hwY : wB ^ 3 = f2 heisBaseUnit.val := by
    have hf2_A1 (a : HeisA1) : f2 (algebraMap HeisA1 HeisA2 a) = f1 a :=
      liftA2_algebraMap f1 (ζB * vB) hvY a
    have hf2_u : f2 u2 = uB :=
      (hf2_A1 u1).trans (IsScalarTower.algebraMap_apply HeisA1 HeisA2 HeisB u1).symm
    have hf2_ζ : f2 (algebraMap K0 HeisA2 zeta3K0) = ζB := by
      change f2 (algebraMap line.R HeisA2 (algebraMap K0 line.R zeta3K0)) = _
      rw [f2.commutes]; rfl
    have h1mζ2u : IsUnit (1 - ζB ^ 2 * uB) := by
      have h := isUnit_one_sub_zeta3_sq_u2.map (algebraMap HeisA2 HeisB)
      simp only [map_sub, map_one, map_mul, map_pow] at h
      have hζ : algebraMap HeisA2 HeisB (algebraMap K0 HeisA2 zeta3K0) = ζB :=
        (IsScalarTower.algebraMap_apply K0 HeisA2 HeisB zeta3K0).symm
      rw [hζ] at h
      exact h
    have hA2 : heisBaseUnit.val * (1 - algebraMap K0 HeisA2 zeta3K0 ^ 2 * u2) =
        1 - algebraMap K0 HeisA2 zeta3K0 * u2 := by
      dsimp [heisBaseUnit]
      change isUnit_one_sub_zeta3_u2.unit.val * (isUnit_one_sub_zeta3_sq_u2.unit⁻¹).val *
        isUnit_one_sub_zeta3_sq_u2.unit.val = _
      rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]; rfl
    have hmap := congrArg f2 hA2
    simp only [map_mul, map_sub, map_one, map_pow, hf2_u, hf2_ζ] at hmap
    apply h1mζ2u.mul_right_cancel
    rw [wB_pow_three, ← hmap]
  liftB f2 wB hwY

def Z_hom : HeisB →ₐ[line.R] HeisB :=
  let f2 : HeisA2 →ₐ[line.R] HeisB := IsScalarTower.toAlgHom line.R HeisA2 HeisB
  let ζB := algebraMap K0 HeisB zeta3K0
  have hwZ : (ζB * wB) ^ 3 = f2 heisBaseUnit.val := by
    rw [mul_pow, zeta3B_cubed, one_mul]
    exact heisE3.root_pow
  liftB f2 (ζB * wB) hwZ

lemma X_hom_u : X_hom uB = algebraMap K0 HeisB zeta3K0 * uB := by
  dsimp [X_hom]; rw [liftB_uB]
  have hu1' : (algebraMap K0 HeisA1 zeta3K0 * u1) ^ 3 =
      algebraMap line.R HeisA1 (poleUnit poles false).val := by
    rw [mul_pow, ← map_pow, zeta3K0_cubed, map_one, one_mul, u1_pow_three]
  change algebraMap HeisA2 HeisB (algebraMap HeisA1 HeisA2 (liftA1 _ hu1' u1)) = _
  rw [liftA1_u1, map_mul, map_mul]
  have hζ : algebraMap HeisA2 HeisB (algebraMap HeisA1 HeisA2 (algebraMap K0 HeisA1 zeta3K0)) =
      algebraMap K0 HeisB zeta3K0 := by
    rw [← IsScalarTower.algebraMap_apply K0 HeisA1 HeisA2,
      ← IsScalarTower.algebraMap_apply K0 HeisA2 HeisB]
  rw [hζ]
  rfl

lemma X_hom_v : X_hom vB = vB := by
  dsimp [X_hom]; exact liftB_vB _ _ _ _ _

lemma X_hom_w :
    X_hom wB = (1 - algebraMap K0 HeisB zeta3K0 ^ 2 * uB) * isUnit_vB.unit⁻¹.val * wB := by
  dsimp [X_hom]; exact liftB_wB _ _ _

lemma Y_hom_u : Y_hom uB = uB := by
  dsimp [Y_hom]; rw [liftB_uB]; rfl

lemma Y_hom_v : Y_hom vB = algebraMap K0 HeisB zeta3K0 * vB := by
  dsimp [Y_hom]; exact liftB_vB _ _ _ _ _

lemma Y_hom_w : Y_hom wB = wB := by
  dsimp [Y_hom]; exact liftB_wB _ _ _

lemma Z_hom_u : Z_hom uB = uB := by
  dsimp only [Z_hom]; exact liftB_algebraMap _ _ _ u2

lemma Z_hom_v : Z_hom vB = vB := by
  dsimp only [Z_hom]; exact liftB_algebraMap _ _ _ v2

lemma Z_hom_w : Z_hom wB = algebraMap K0 HeisB zeta3K0 * wB := by
  dsimp [Z_hom]; exact liftB_wB _ _ _

lemma hom_map_zeta3 (g : HeisB →ₐ[line.R] HeisB) :
    g (algebraMap K0 HeisB zeta3K0) = algebraMap K0 HeisB zeta3K0 := by
  change g (algebraMap line.R HeisB (algebraMap K0 line.R zeta3K0)) = _
  exact g.commutes _

lemma X_hom_cube : X_hom.comp (X_hom.comp X_hom) = AlgHom.id line.R HeisB := by
  apply B_algHom_ext
  · simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq, X_hom_u,
      map_mul, hom_map_zeta3]
    calc algebraMap K0 HeisB zeta3K0 * (algebraMap K0 HeisB zeta3K0 *
          (algebraMap K0 HeisB zeta3K0 * uB))
        = algebraMap K0 HeisB zeta3K0 ^ 3 * uB := by ring
      _ = uB := by rw [zeta3B_cubed, one_mul]
  · simp [X_hom_v]
  · simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq]
    have hvi : X_hom isUnit_vB.unit⁻¹.val = isUnit_vB.unit⁻¹.val := by
      apply isUnit_vB.mul_right_cancel
      calc X_hom isUnit_vB.unit⁻¹.val * vB
          = X_hom isUnit_vB.unit⁻¹.val * X_hom vB := by rw [X_hom_v]
        _ = X_hom (isUnit_vB.unit⁻¹.val * vB) := (map_mul X_hom _ _).symm
        _ = 1 := by rw [show isUnit_vB.unit⁻¹.val * vB = 1 from isUnit_vB.unit.inv_mul, map_one]
        _ = isUnit_vB.unit⁻¹.val * vB := isUnit_vB.unit.inv_mul.symm
    rw [X_hom_w]
    simp only [map_mul, map_sub, map_one, map_pow, hom_map_zeta3, hvi, X_hom_u, X_hom_w]
    have hζ3 : algebraMap K0 HeisB zeta3K0 ^ 3 = 1 := zeta3B_cubed
    have hζ4 : algebraMap K0 HeisB zeta3K0 ^ 4 = algebraMap K0 HeisB zeta3K0 := by
      calc algebraMap K0 HeisB zeta3K0 ^ 4 = algebraMap K0 HeisB zeta3K0 ^ 3 * algebraMap K0 HeisB zeta3K0 := by ring
        _ = algebraMap K0 HeisB zeta3K0 := by rw [hζ3, one_mul]
    have hfact : (1 - uB) * ((1 - algebraMap K0 HeisB zeta3K0 * uB) *
        (1 - algebraMap K0 HeisB zeta3K0 ^ 2 * uB)) = vB ^ 3 := zeta3_fact_B
    have hlin : (1 - algebraMap K0 HeisB zeta3K0 ^ 2 * (algebraMap K0 HeisB zeta3K0 * (algebraMap K0 HeisB zeta3K0 * uB))) *
        isUnit_vB.unit⁻¹.val * ((1 - algebraMap K0 HeisB zeta3K0 ^ 2 * (algebraMap K0 HeisB zeta3K0 * uB)) *
        isUnit_vB.unit⁻¹.val * ((1 - algebraMap K0 HeisB zeta3K0 ^ 2 * uB) * isUnit_vB.unit⁻¹.val * wB)) =
        ((1 - uB) * ((1 - algebraMap K0 HeisB zeta3K0 * uB) * (1 - algebraMap K0 HeisB zeta3K0 ^ 2 * uB))) *
        (isUnit_vB.unit⁻¹.val) ^ 3 * wB := by
      calc _ = (1 - algebraMap K0 HeisB zeta3K0 ^ 4 * uB) *
            (1 - algebraMap K0 HeisB zeta3K0 ^ 3 * uB) *
            (1 - algebraMap K0 HeisB zeta3K0 ^ 2 * uB) * (isUnit_vB.unit⁻¹.val) ^ 3 * wB := by ring
        _ = ((1 - uB) * ((1 - algebraMap K0 HeisB zeta3K0 * uB) *
            (1 - algebraMap K0 HeisB zeta3K0 ^ 2 * uB))) * (isUnit_vB.unit⁻¹.val) ^ 3 * wB := by
            rw [hζ4, hζ3, one_mul]; ring
    rw [hlin, hfact]
    have hinv : isUnit_vB.unit⁻¹.val * vB = 1 := isUnit_vB.unit.inv_mul
    calc vB ^ 3 * (isUnit_vB.unit⁻¹.val) ^ 3 * wB
        = (isUnit_vB.unit⁻¹.val * vB) ^ 3 * wB := by ring
      _ = wB := by rw [hinv]; simp

lemma Y_hom_cube : Y_hom.comp (Y_hom.comp Y_hom) = AlgHom.id line.R HeisB := by
  apply B_algHom_ext
  · simp [Y_hom_u]
  · simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq, Y_hom_v,
      map_mul, hom_map_zeta3]
    calc algebraMap K0 HeisB zeta3K0 * (algebraMap K0 HeisB zeta3K0 *
          (algebraMap K0 HeisB zeta3K0 * vB))
        = algebraMap K0 HeisB zeta3K0 ^ 3 * vB := by ring
      _ = vB := by rw [zeta3B_cubed, one_mul]
  · simp [Y_hom_w]

lemma Z_hom_cube : Z_hom.comp (Z_hom.comp Z_hom) = AlgHom.id line.R HeisB := by
  apply B_algHom_ext
  · simp [Z_hom_u]
  · simp [Z_hom_v]
  · simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq, Z_hom_w,
      map_mul, hom_map_zeta3]
    calc algebraMap K0 HeisB zeta3K0 * (algebraMap K0 HeisB zeta3K0 *
          (algebraMap K0 HeisB zeta3K0 * wB))
        = algebraMap K0 HeisB zeta3K0 ^ 3 * wB := by ring
      _ = wB := by rw [zeta3B_cubed, one_mul]

def X_aut : HeisB ≃ₐ[line.R] HeisB :=
  { X_hom with
    invFun := X_hom.comp X_hom
    left_inv := fun x => DFunLike.congr_fun X_hom_cube x
    right_inv := fun x => DFunLike.congr_fun X_hom_cube x }

def Y_aut : HeisB ≃ₐ[line.R] HeisB :=
  { Y_hom with
    invFun := Y_hom.comp Y_hom
    left_inv := fun x => DFunLike.congr_fun Y_hom_cube x
    right_inv := fun x => DFunLike.congr_fun Y_hom_cube x }

def Z_aut : HeisB ≃ₐ[line.R] HeisB :=
  { Z_hom with
    invFun := Z_hom.comp Z_hom
    left_inv := fun x => DFunLike.congr_fun Z_hom_cube x
    right_inv := fun x => DFunLike.congr_fun Z_hom_cube x }

lemma X_aut_cube : X_aut ^ 3 = 1 := by
  ext x; exact DFunLike.congr_fun X_hom_cube x

lemma Y_aut_cube : Y_aut ^ 3 = 1 := by
  ext x; exact DFunLike.congr_fun Y_hom_cube x

lemma Z_aut_cube : Z_aut ^ 3 = 1 := by
  ext x; exact DFunLike.congr_fun Z_hom_cube x

lemma aut_comm_Z_X : Z_aut * X_aut = X_aut * Z_aut := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply B_algHom_ext
  · change Z_hom (X_hom uB) = X_hom (Z_hom uB)
    rw [X_hom_u, Z_hom_u, map_mul, hom_map_zeta3, Z_hom_u, X_hom_u]
  · change Z_hom (X_hom vB) = X_hom (Z_hom vB)
    rw [X_hom_v, Z_hom_v, X_hom_v]
  · change Z_hom (X_hom wB) = X_hom (Z_hom wB)
    have hvi : Z_hom isUnit_vB.unit⁻¹.val = isUnit_vB.unit⁻¹.val := by
      apply isUnit_vB.mul_right_cancel
      calc Z_hom isUnit_vB.unit⁻¹.val * vB
          = Z_hom isUnit_vB.unit⁻¹.val * Z_hom vB := by rw [Z_hom_v]
        _ = Z_hom (isUnit_vB.unit⁻¹.val * vB) := (map_mul Z_hom _ _).symm
        _ = 1 := by rw [show isUnit_vB.unit⁻¹.val * vB = 1 from isUnit_vB.unit.inv_mul, map_one]
        _ = isUnit_vB.unit⁻¹.val * vB := isUnit_vB.unit.inv_mul.symm
    rw [X_hom_w, Z_hom_w]
    simp only [map_mul, map_sub, map_one, map_pow, hom_map_zeta3, Z_hom_u, hvi, Z_hom_w, X_hom_w]
    ring

lemma aut_comm_Z_Y : Z_aut * Y_aut = Y_aut * Z_aut := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply B_algHom_ext
  · change Z_hom (Y_hom uB) = Y_hom (Z_hom uB); simp [Y_hom_u, Z_hom_u]
  · change Z_hom (Y_hom vB) = Y_hom (Z_hom vB)
    rw [Y_hom_v, Z_hom_v, map_mul, hom_map_zeta3, Z_hom_v, Y_hom_v]
  · change Z_hom (Y_hom wB) = Y_hom (Z_hom wB)
    rw [Y_hom_w, Z_hom_w, map_mul, hom_map_zeta3, Y_hom_w]

lemma aut_comm_relation : X_aut * Y_aut = Z_aut * Y_aut * X_aut := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply B_algHom_ext
  · change X_hom (Y_hom uB) = Z_hom (Y_hom (X_hom uB))
    rw [Y_hom_u, X_hom_u, map_mul, hom_map_zeta3, Y_hom_u, map_mul, hom_map_zeta3, Z_hom_u]
  · change X_hom (Y_hom vB) = Z_hom (Y_hom (X_hom vB))
    rw [Y_hom_v, X_hom_v, map_mul, hom_map_zeta3, X_hom_v, Y_hom_v, map_mul, hom_map_zeta3, Z_hom_v]
  · change X_hom (Y_hom wB) = Z_hom (Y_hom (X_hom wB))
    rw [Y_hom_w, X_hom_w]
    have hvi : Y_hom isUnit_vB.unit⁻¹.val = algebraMap K0 HeisB zeta3K0 ^ 2 * isUnit_vB.unit⁻¹.val := by
      apply isUnit_vB.mul_right_cancel
      have hY : Y_hom isUnit_vB.unit⁻¹.val * (algebraMap K0 HeisB zeta3K0 * vB) = 1 := by
        rw [← Y_hom_v, ← map_mul, show isUnit_vB.unit⁻¹.val * vB = 1 from isUnit_vB.unit.inv_mul,
          map_one]
      have h1 : Y_hom isUnit_vB.unit⁻¹.val * vB = algebraMap K0 HeisB zeta3K0 ^ 2 := by
        calc Y_hom isUnit_vB.unit⁻¹.val * vB
            = algebraMap K0 HeisB zeta3K0 ^ 3 * (Y_hom isUnit_vB.unit⁻¹.val * vB) := by
                rw [zeta3B_cubed, one_mul]
          _ = algebraMap K0 HeisB zeta3K0 ^ 2 *
                (Y_hom isUnit_vB.unit⁻¹.val * (algebraMap K0 HeisB zeta3K0 * vB)) := by ring
          _ = algebraMap K0 HeisB zeta3K0 ^ 2 := by rw [hY, mul_one]
      rw [h1, mul_assoc, show isUnit_vB.unit⁻¹.val * vB = 1 from isUnit_vB.unit.inv_mul, mul_one]
    have hZvi : Z_hom isUnit_vB.unit⁻¹.val = isUnit_vB.unit⁻¹.val := by
      apply isUnit_vB.mul_right_cancel
      calc Z_hom isUnit_vB.unit⁻¹.val * vB
          = Z_hom isUnit_vB.unit⁻¹.val * Z_hom vB := by rw [Z_hom_v]
        _ = Z_hom (isUnit_vB.unit⁻¹.val * vB) := (map_mul Z_hom _ _).symm
        _ = 1 := by rw [show isUnit_vB.unit⁻¹.val * vB = 1 from isUnit_vB.unit.inv_mul, map_one]
        _ = isUnit_vB.unit⁻¹.val * vB := isUnit_vB.unit.inv_mul.symm
    simp only [map_mul, map_sub, map_one, map_pow, hom_map_zeta3, Y_hom_u, hvi, Y_hom_w,
      Z_hom_u, hZvi, Z_hom_w]
    have hζ3 : algebraMap K0 HeisB zeta3K0 ^ 3 = 1 := zeta3B_cubed
    calc (1 - algebraMap K0 HeisB zeta3K0 ^ 2 * uB) * isUnit_vB.unit⁻¹.val * wB
        = algebraMap K0 HeisB zeta3K0 ^ 3 * ((1 - algebraMap K0 HeisB zeta3K0 ^ 2 * uB) *
            isUnit_vB.unit⁻¹.val * wB) := by rw [hζ3, one_mul]
      _ = _ := by ring

@[ext]
structure UT3 where
  a : ZMod 3
  b : ZMod 3
  c : ZMod 3
deriving DecidableEq

instance : One UT3 := ⟨⟨0, 0, 0⟩⟩

instance : Mul UT3 :=
  ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩⟩

instance : Inv UT3 :=
  ⟨fun x => ⟨-x.a, -x.b, -x.c + x.a * x.b⟩⟩

lemma ut3_mul_a (x y : UT3) : (x * y).a = x.a + y.a := rfl
lemma ut3_mul_b (x y : UT3) : (x * y).b = x.b + y.b := rfl
lemma ut3_mul_c (x y : UT3) : (x * y).c = x.c + y.c + x.a * y.b := rfl
lemma ut3_one_a : (1 : UT3).a = 0 := rfl
lemma ut3_one_b : (1 : UT3).b = 0 := rfl
lemma ut3_one_c : (1 : UT3).c = 0 := rfl
lemma ut3_inv_a (x : UT3) : x⁻¹.a = -x.a := rfl
lemma ut3_inv_b (x : UT3) : x⁻¹.b = -x.b := rfl
lemma ut3_inv_c (x : UT3) : x⁻¹.c = -x.c + x.a * x.b := rfl

instance : Group UT3 where
  mul_assoc x y z := by ext <;> simp only [ut3_mul_a, ut3_mul_b, ut3_mul_c] <;> ring
  one_mul x := by
    ext <;> simp only [ut3_mul_a, ut3_mul_b, ut3_mul_c, ut3_one_a, ut3_one_b, ut3_one_c] <;> ring
  mul_one x := by
    ext <;> simp only [ut3_mul_a, ut3_mul_b, ut3_mul_c, ut3_one_a, ut3_one_b, ut3_one_c] <;> ring
  inv_mul_cancel x := by
    ext <;> simp only [ut3_mul_a, ut3_mul_b, ut3_mul_c, ut3_one_a, ut3_one_b, ut3_one_c,
      ut3_inv_a, ut3_inv_b, ut3_inv_c] <;> ring

instance : Finite UT3 :=
  Finite.of_injective (fun g : UT3 => (g.a, g.b, g.c))
    (fun x y h => UT3.ext (congrArg (·.1) h) (congrArg (·.2.1) h) (congrArg (·.2.2) h))

instance : TopologicalSpace UT3 := ⊥
instance : DiscreteTopology UT3 := ⟨rfl⟩

def ut3ToMat : UT3 →* Matrix (Fin 3) (Fin 3) (ZMod 3) where
  toFun g := !![1, g.a, g.c; 0, 1, g.b; 0, 0, 1]
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  map_mul' x y := by
    have ha : (x * y).a = x.a + y.a := rfl
    have hb : (x * y).b = x.b + y.b := rfl
    have hc : (x * y).c = x.c + y.c + x.a * y.b := rfl
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, ha, hb, hc] <;> ring

lemma ut3ToMat_injective : Function.Injective ut3ToMat := by
  intro _ _ h
  have ha := congrArg (fun M => M 0 1) h
  have hb := congrArg (fun M => M 1 2) h
  have hc := congrArg (fun M => M 0 2) h
  ext <;> simpa [ut3ToMat] using (by first | exact ha | exact hb | exact hc)

lemma X_aut_pow_add (a b : ZMod 3) :
    X_aut ^ (a + b).val = X_aut ^ a.val * X_aut ^ b.val := by
  rw [← pow_add]
  have h : (a.val + b.val) % 3 = (a + b).val := ZMod.val_add a b
  have hdiv : ∃ k : ℕ, a.val + b.val = (a + b).val + 3 * k := ⟨(a.val + b.val) / 3, by rw [← h]; omega⟩
  obtain ⟨k, hk⟩ := hdiv
  rw [hk, pow_add, pow_mul, X_aut_cube, one_pow, mul_one]

lemma Y_aut_pow_add (a b : ZMod 3) :
    Y_aut ^ (a + b).val = Y_aut ^ a.val * Y_aut ^ b.val := by
  rw [← pow_add]
  have h : (a.val + b.val) % 3 = (a + b).val := ZMod.val_add a b
  have hdiv : ∃ k : ℕ, a.val + b.val = (a + b).val + 3 * k := ⟨(a.val + b.val) / 3, by rw [← h]; omega⟩
  obtain ⟨k, hk⟩ := hdiv
  rw [hk, pow_add, pow_mul, Y_aut_cube, one_pow, mul_one]

lemma Z_aut_pow_add (a b : ZMod 3) :
    Z_aut ^ (a + b).val = Z_aut ^ a.val * Z_aut ^ b.val := by
  rw [← pow_add]
  have h : (a.val + b.val) % 3 = (a + b).val := ZMod.val_add a b
  have hdiv : ∃ k : ℕ, a.val + b.val = (a + b).val + 3 * k := ⟨(a.val + b.val) / 3, by rw [← h]; omega⟩
  obtain ⟨k, hk⟩ := hdiv
  rw [hk, pow_add, pow_mul, Z_aut_cube, one_pow, mul_one]

lemma Z_aut_pow_eq (c : ℕ) : Z_aut ^ c = Z_aut ^ ((c : ZMod 3).val) := by
  have hmod : c % 3 = ((c : ZMod 3).val) := by simp [ZMod.val_natCast]
  have hdiv : ∃ k : ℕ, c = (c : ZMod 3).val + 3 * k := ⟨c / 3, by rw [← hmod]; omega⟩
  obtain ⟨k, hk⟩ := hdiv
  nth_rw 1 [hk]
  rw [pow_add, pow_mul, Z_aut_cube, one_pow, mul_one]

private lemma X_aut_mul_Z_aut_pow (k : ℕ) :
    X_aut * Z_aut ^ k = Z_aut ^ k * X_aut := by
  induction k with
  | zero => simp
  | succ j ihj =>
    rw [pow_succ, ← mul_assoc, ihj, mul_assoc, ← aut_comm_Z_X, ← mul_assoc]

lemma X_aut_pow_comm_Z (m k : ℕ) :
    X_aut ^ m * Z_aut ^ k = Z_aut ^ k * X_aut ^ m := by
  induction m with
  | zero => simp
  | succ m ihm =>
    rw [pow_succ, mul_assoc, X_aut_mul_Z_aut_pow, ← mul_assoc, ihm, mul_assoc]

private lemma Y_aut_mul_Z_aut_pow (k : ℕ) :
    Y_aut * Z_aut ^ k = Z_aut ^ k * Y_aut := by
  induction k with
  | zero => simp
  | succ j ihj =>
    rw [pow_succ, ← mul_assoc, ihj, mul_assoc, ← aut_comm_Z_Y, ← mul_assoc]

lemma Y_aut_pow_comm_Z (n k : ℕ) :
    Y_aut ^ n * Z_aut ^ k = Z_aut ^ k * Y_aut ^ n := by
  induction n with
  | zero => simp
  | succ n ihn =>
    rw [pow_succ, mul_assoc, Y_aut_mul_Z_aut_pow, ← mul_assoc, ihn, mul_assoc]

lemma X_aut_pow_mul_Y_aut (k : ℕ) :
    X_aut ^ k * Y_aut = Z_aut ^ k * Y_aut * X_aut ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc X_aut ^ (k + 1) * Y_aut
        = X_aut ^ k * (X_aut * Y_aut) := by rw [pow_succ, mul_assoc]
      _ = X_aut ^ k * (Z_aut * Y_aut * X_aut) := by rw [aut_comm_relation]
      _ = (X_aut ^ k * Z_aut) * Y_aut * X_aut := by simp only [mul_assoc]
      _ = (Z_aut * X_aut ^ k) * Y_aut * X_aut := by
            simpa using congrArg (fun t => t * Y_aut * X_aut) (X_aut_pow_comm_Z k 1)
      _ = Z_aut * (X_aut ^ k * Y_aut) * X_aut := by simp only [mul_assoc]
      _ = Z_aut * (Z_aut ^ k * Y_aut * X_aut ^ k) * X_aut := by rw [ih]
      _ = Z_aut ^ (k + 1) * Y_aut * X_aut ^ (k + 1) := by
            rw [pow_succ', pow_succ]; simp only [mul_assoc]

lemma X_aut_pow_mul_Y_aut_pow (m n : ℕ) :
    X_aut ^ m * Y_aut ^ n = Z_aut ^ (m * n) * Y_aut ^ n * X_aut ^ m := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc X_aut ^ m * Y_aut ^ (n + 1)
        = (X_aut ^ m * Y_aut ^ n) * Y_aut := by rw [pow_succ, ← mul_assoc]
      _ = (Z_aut ^ (m * n) * Y_aut ^ n * X_aut ^ m) * Y_aut := by rw [ih]
      _ = Z_aut ^ (m * n) * Y_aut ^ n * (X_aut ^ m * Y_aut) := by simp only [mul_assoc]
      _ = Z_aut ^ (m * n) * Y_aut ^ n * (Z_aut ^ m * Y_aut * X_aut ^ m) := by
            rw [X_aut_pow_mul_Y_aut]
      _ = Z_aut ^ (m * n) * (Y_aut ^ n * Z_aut ^ m) * Y_aut * X_aut ^ m := by
            simp only [mul_assoc]
      _ = Z_aut ^ (m * n) * (Z_aut ^ m * Y_aut ^ n) * Y_aut * X_aut ^ m := by
            rw [Y_aut_pow_comm_Z]
      _ = Z_aut ^ (m * (n + 1)) * Y_aut ^ (n + 1) * X_aut ^ m := by
            rw [mul_add, mul_one, pow_add, pow_succ]; simp only [mul_assoc]

def heisAut : UT3 →* (HeisB ≃ₐ[line.R] HeisB) where
  toFun g := Z_aut ^ g.c.val * Y_aut ^ g.b.val * X_aut ^ g.a.val
  map_one' := by
    change Z_aut ^ (0 : ZMod 3).val * Y_aut ^ (0 : ZMod 3).val * X_aut ^ (0 : ZMod 3).val = 1
    simp [ZMod.val_zero]
  map_mul' g₁ g₂ := by
    have hxy : X_aut ^ g₁.a.val * Y_aut ^ g₂.b.val =
        Z_aut ^ (g₁.a.val * g₂.b.val) * Y_aut ^ g₂.b.val * X_aut ^ g₁.a.val :=
      X_aut_pow_mul_Y_aut_pow g₁.a.val g₂.b.val
    have hpow : (g₁ * g₂).a = g₁.a + g₂.a ∧ (g₁ * g₂).b = g₁.b + g₂.b ∧
        (g₁ * g₂).c = g₁.c + g₂.c + g₁.a * g₂.b := ⟨rfl, rfl, rfl⟩
    rw [hpow.1, hpow.2.1, hpow.2.2]
    rw [X_aut_pow_add, Y_aut_pow_add, Z_aut_pow_add, Z_aut_pow_add,
      show Z_aut ^ (g₁.a * g₂.b).val = Z_aut ^ (g₁.a.val * g₂.b.val) by
        rw [Z_aut_pow_eq (g₁.a.val * g₂.b.val), Nat.cast_mul, ZMod.natCast_zmod_val,
          ZMod.natCast_zmod_val]]
    calc Z_aut ^ g₁.c.val * Z_aut ^ g₂.c.val * Z_aut ^ (g₁.a.val * g₂.b.val) *
          (Y_aut ^ g₁.b.val * Y_aut ^ g₂.b.val) * (X_aut ^ g₁.a.val * X_aut ^ g₂.a.val)
        = Z_aut ^ g₁.c.val * Z_aut ^ g₂.c.val * (Z_aut ^ (g₁.a.val * g₂.b.val) * Y_aut ^ g₁.b.val) *
          Y_aut ^ g₂.b.val * X_aut ^ g₁.a.val * X_aut ^ g₂.a.val := by simp only [mul_assoc]
      _ = Z_aut ^ g₁.c.val * Z_aut ^ g₂.c.val * (Y_aut ^ g₁.b.val * Z_aut ^ (g₁.a.val * g₂.b.val)) *
          Y_aut ^ g₂.b.val * X_aut ^ g₁.a.val * X_aut ^ g₂.a.val := by
            rw [← Y_aut_pow_comm_Z g₁.b.val (g₁.a.val * g₂.b.val)]
      _ = Z_aut ^ g₁.c.val * (Z_aut ^ g₂.c.val * Y_aut ^ g₁.b.val) *
          (Z_aut ^ (g₁.a.val * g₂.b.val) * Y_aut ^ g₂.b.val * X_aut ^ g₁.a.val) *
          X_aut ^ g₂.a.val := by simp only [mul_assoc]
      _ = Z_aut ^ g₁.c.val * (Y_aut ^ g₁.b.val * Z_aut ^ g₂.c.val) *
          (X_aut ^ g₁.a.val * Y_aut ^ g₂.b.val) * X_aut ^ g₂.a.val := by
            rw [← Y_aut_pow_comm_Z, ← hxy]
      _ = Z_aut ^ g₁.c.val * Y_aut ^ g₁.b.val * (Z_aut ^ g₂.c.val * X_aut ^ g₁.a.val) *
          Y_aut ^ g₂.b.val * X_aut ^ g₂.a.val := by simp only [mul_assoc]
      _ = Z_aut ^ g₁.c.val * Y_aut ^ g₁.b.val * (X_aut ^ g₁.a.val * Z_aut ^ g₂.c.val) *
          Y_aut ^ g₂.b.val * X_aut ^ g₂.a.val := by
            rw [← X_aut_pow_comm_Z]
      _ = Z_aut ^ g₁.c.val * Y_aut ^ g₁.b.val * X_aut ^ g₁.a.val *
          (Z_aut ^ g₂.c.val * Y_aut ^ g₂.b.val * X_aut ^ g₂.a.val) := by simp only [mul_assoc]

lemma heisAut_apply_uB (g : UT3) :
    heisAut g uB = algebraMap K0 HeisB zeta3K0 ^ g.a.val * uB := by
  change (Z_aut ^ g.c.val * Y_aut ^ g.b.val * X_aut ^ g.a.val) uB = _
  have hX (k : ℕ) : (X_aut ^ k) uB = algebraMap K0 HeisB zeta3K0 ^ k * uB := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih]
      change X_hom (algebraMap K0 HeisB zeta3K0 ^ k * uB) = _
      rw [map_mul, map_pow, hom_map_zeta3, X_hom_u, pow_succ']
      ring
  have hY (k : ℕ) : (Y_aut ^ k) uB = uB := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', AlgEquiv.mul_apply, ih]; exact Y_hom_u
  have hZ (k : ℕ) : (Z_aut ^ k) uB = uB := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', AlgEquiv.mul_apply, ih]; exact Z_hom_u
  have hcomm (e : HeisB ≃ₐ[line.R] HeisB) :
      e (algebraMap K0 HeisB zeta3K0) = algebraMap K0 HeisB zeta3K0 := by
    change e (algebraMap line.R HeisB (algebraMap K0 line.R zeta3K0)) = _
    exact e.commutes _
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hX, map_mul, map_pow, hcomm, hY,
    map_mul, map_pow, hcomm, hZ]

lemma heisAut_apply_vB (g : UT3) :
    heisAut g vB = algebraMap K0 HeisB zeta3K0 ^ g.b.val * vB := by
  change (Z_aut ^ g.c.val * Y_aut ^ g.b.val * X_aut ^ g.a.val) vB = _
  have hX (k : ℕ) : (X_aut ^ k) vB = vB := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', AlgEquiv.mul_apply, ih]; exact X_hom_v
  have hY (k : ℕ) : (Y_aut ^ k) vB = algebraMap K0 HeisB zeta3K0 ^ k * vB := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih]
      change Y_hom (algebraMap K0 HeisB zeta3K0 ^ k * vB) = _
      rw [map_mul, map_pow, hom_map_zeta3, Y_hom_v, pow_succ']
      ring
  have hZ (k : ℕ) : (Z_aut ^ k) vB = vB := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', AlgEquiv.mul_apply, ih]; exact Z_hom_v
  have hcomm (e : HeisB ≃ₐ[line.R] HeisB) :
      e (algebraMap K0 HeisB zeta3K0) = algebraMap K0 HeisB zeta3K0 := by
    change e (algebraMap line.R HeisB (algebraMap K0 line.R zeta3K0)) = _
    exact e.commutes _
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hX, hY, map_mul, map_pow, hcomm, hZ]

lemma heisAut_00c_wB (c : ZMod 3) :
    heisAut ⟨0, 0, c⟩ wB = algebraMap K0 HeisB zeta3K0 ^ c.val * wB := by
  change (Z_aut ^ c.val * Y_aut ^ 0 * X_aut ^ 0) wB = _
  simp only [pow_zero, mul_one]
  induction c.val with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih]
    change Z_hom (algebraMap K0 HeisB zeta3K0 ^ k * wB) = _
    rw [map_mul, map_pow, hom_map_zeta3, Z_hom_w, pow_succ']
    ring

lemma eq_zeta3_pow_zmod {r : ℂ} (hr : r ^ 3 = 1) :
    ∃ a : ZMod 3, r = zeta3 ^ a.val := by
  have hfac : (r - 1) * (r - zeta3) * (r - zeta3 ^ 2) =
      r ^ 3 - (1 + zeta3 + zeta3 ^ 2) * r ^ 2 + (zeta3 + zeta3 ^ 2 + zeta3 ^ 3) * r - zeta3 ^ 3 := by
    ring
  rw [show 1 + zeta3 + zeta3 ^ 2 = 0 by linear_combination zeta3_sq_add,
    show zeta3 + zeta3 ^ 2 + zeta3 ^ 3 = 0 by
      rw [show zeta3 + zeta3 ^ 2 = -1 by linear_combination zeta3_sq_add, zeta3_cubed]; ring,
    hr, zeta3_cubed] at hfac
  norm_num at hfac
  rcases hfac with (h1 | h2) | h3
  · exact ⟨0, by rw [ZMod.val_zero]; simp [sub_eq_zero.mp h1]⟩
  · exact ⟨1, by rw [show (1 : ZMod 3).val = 1 from rfl]; simp [sub_eq_zero.mp h2]⟩
  · exact ⟨2, by rw [show (2 : ZMod 3).val = 2 from rfl]; simp [sub_eq_zero.mp h3]⟩

lemma zeta3_zmod_pow_inj {a b : ZMod 3} (h : zeta3 ^ a.val = zeta3 ^ b.val) : a = b := by
  have h2 : zeta3 ^ 2 ≠ 1 := by
    intro h'; have hsq := zeta3_sq_add; rw [h'] at hsq
    have : zeta3 = -2 := by linear_combination hsq
    have h3 := zeta3_cubed; rw [this] at h3; norm_num at h3
  have hnz : zeta3 ≠ 0 := by
    intro h0; have h3 := zeta3_cubed; rw [h0] at h3; norm_num at h3
  fin_cases a <;> fin_cases b
  · rfl
  · exfalso; change zeta3 ^ 0 = zeta3 ^ 1 at h; exact zeta3_ne_one (by simpa using h.symm)
  · exfalso; change zeta3 ^ 0 = zeta3 ^ 2 at h; exact h2 (by simpa using h.symm)
  · exfalso; change zeta3 ^ 1 = zeta3 ^ 0 at h; exact zeta3_ne_one (by simpa using h)
  · rfl
  · exfalso
    change zeta3 ^ 1 = zeta3 ^ 2 at h
    exact zeta3_ne_one (mul_left_cancel₀ hnz (by rw [pow_two, pow_one] at h; rw [mul_one]; exact h.symm))
  · exfalso; change zeta3 ^ 2 = zeta3 ^ 0 at h; exact h2 (by simpa using h)
  · exfalso
    change zeta3 ^ 2 = zeta3 ^ 1 at h
    exact zeta3_ne_one (mul_left_cancel₀ hnz (by rw [pow_two, pow_one] at h; rw [mul_one]; exact h))
  · rfl

-- Bridge helpers between `heisEt.Fiber x` and `Sol x.toRingHom HeisB`
def fiberToHeis {x : Sol ιK0 line.R} (q : heisEt.Fiber x) : Sol x.toRingHom HeisB :=
  ⟨q.toRingHom, q.commutes⟩

def heisToHom {x : Sol ιK0 line.R} (q : heisEt.Fiber x) : HeisB →+* ℂ :=
  (fiberToHeis q).toRingHom

lemma heisToHom_commutes {x : Sol ιK0 line.R} (q : heisEt.Fiber x) (r : line.R) :
    heisToHom q (algebraMap line.R HeisB r) = x r :=
  (fiberToHeis q).commutes r

def heisToFiber {x : Sol ιK0 line.R} (q : Sol x.toRingHom HeisB) : heisEt.Fiber x :=
  ⟨q.toRingHom, q.commutes⟩

def fiberCompAut {x : Sol ιK0 line.R} (q : heisEt.Fiber x)
    (e : HeisB ≃ₐ[line.R] HeisB) : heisEt.Fiber x :=
  heisToFiber ((fiberToHeis q).comp e.toAlgHom)

lemma sol_heis_algHom_ext {x : Sol ιK0 line.R} {q₁ q₂ : heisEt.Fiber x}
    (hu : heisToHom q₁ uB = heisToHom q₂ uB)
    (hv : heisToHom q₁ vB = heisToHom q₂ vB)
    (hw : heisToHom q₁ wB = heisToHom q₂ wB) : q₁ = q₂ := by
  letI := x.toRingHom.toAlgebra
  let g₁ : HeisB →ₐ[line.R] ℂ := ⟨heisToHom q₁, heisToHom_commutes q₁⟩
  let g₂ : HeisB →ₐ[line.R] ℂ := ⟨heisToHom q₂, heisToHom_commutes q₂⟩
  have heq : g₁ = g₂ := B_algHom_ext hu hv hw
  exact Sol.ext fun r => DFunLike.congr_fun (congrArg AlgHom.toRingHom heq) r

lemma heis_fiber_uB_ne_zero {x : Sol ιK0 line.R} (q : heisEt.Fiber x) :
    heisToHom q uB ≠ 0 := by
  intro hz
  have hpow : (heisToHom q uB) ^ 3 = x (poleUnit poles false).val := by
    rw [← map_pow, uB_pow_three]
    exact heisToHom_commutes q (poleUnit poles false).val
  rw [hz, zero_pow (by decide)] at hpow
  exact ((poleUnit poles false).isUnit.map x.toRingHom).ne_zero hpow.symm

lemma heis_fiber_vB_ne_zero {x : Sol ιK0 line.R} (q : heisEt.Fiber x) :
    heisToHom q vB ≠ 0 := by
  intro hz
  have hpow : (heisToHom q vB) ^ 3 = x (-(poleUnit poles true).val) := by
    rw [← map_pow, vB_pow_three]
    exact heisToHom_commutes q (-(poleUnit poles true).val)
  rw [hz, zero_pow (by decide)] at hpow
  exact ((poleUnit poles true).isUnit.neg.map x.toRingHom).ne_zero hpow.symm

lemma heis_fiber_wB_ne_zero {x : Sol ιK0 line.R} (q : heisEt.Fiber x) :
    heisToHom q wB ≠ 0 := by
  intro hz
  have hpow : (heisToHom q wB) ^ 3 = heisToHom q (algebraMap HeisA2 HeisB heisBaseUnit.val) := by
    rw [← map_pow, show wB ^ 3 = algebraMap HeisA2 HeisB heisBaseUnit.val from heisE3.root_pow]
  rw [hz, zero_pow (by decide)] at hpow
  exact ((heisBaseUnit.isUnit.map (algebraMap HeisA2 HeisB)).map (heisToHom q)).ne_zero hpow.symm

lemma fiberCompAut_apply {x : Sol ιK0 line.R} (q : heisEt.Fiber x)
    (e : HeisB ≃ₐ[line.R] HeisB) (a : HeisB) :
    heisToHom (fiberCompAut q e) a = heisToHom q (e a) := rfl

lemma fiberCompAut_mul {x : Sol ιK0 line.R} (q : heisEt.Fiber x)
    (e₁ e₂ : HeisB ≃ₐ[line.R] HeisB) :
    fiberCompAut q (e₁ * e₂) = fiberCompAut (fiberCompAut q e₁) e₂ := rfl

lemma fiberCompAut_one {x : Sol ιK0 line.R} (q : heisEt.Fiber x) :
    fiberCompAut q 1 = q := Sol.ext fun _ => rfl

def heisFiberEquiv {x : Sol ιK0 line.R} (q₀ : heisEt.Fiber x) :
    UT3 ≃ heisEt.Fiber x := by
  refine Equiv.ofBijective (fun g => fiberCompAut q₀ (heisAut g)) ⟨?_, ?_⟩
  · intro g₁ g₂ h
    have hu : heisToHom (fiberCompAut q₀ (heisAut g₁)) uB =
        heisToHom (fiberCompAut q₀ (heisAut g₂)) uB :=
      congrArg (fun f : heisEt.Fiber x => heisToHom f uB) h
    have hv : heisToHom (fiberCompAut q₀ (heisAut g₁)) vB =
        heisToHom (fiberCompAut q₀ (heisAut g₂)) vB :=
      congrArg (fun f : heisEt.Fiber x => heisToHom f vB) h
    simp only [fiberCompAut_apply, heisAut_apply_uB, heisAut_apply_vB, map_mul, map_pow] at hu hv
    have hζ_q0 : heisToHom q₀ (algebraMap K0 HeisB zeta3K0) = zeta3 := by
      change heisToHom q₀ (algebraMap line.R HeisB (algebraMap K0 line.R zeta3K0)) = _
      rw [heisToHom_commutes, Sol.commutes]
      rfl
    rw [hζ_q0] at hu hv
    have ha : g₁.a = g₂.a := zeta3_zmod_pow_inj (mul_right_cancel₀ (heis_fiber_uB_ne_zero q₀) hu)
    have hb : g₁.b = g₂.b := zeta3_zmod_pow_inj (mul_right_cancel₀ (heis_fiber_vB_ne_zero q₀) hv)
    have hc : g₁.c = g₂.c := by
      have hg1 : g₁ = ⟨g₁.a, g₁.b, 0⟩ * ⟨0, 0, g₁.c⟩ := by
        ext <;> simp only [ut3_mul_a, ut3_mul_b, ut3_mul_c] <;> ring
      have hg2 : g₂ = ⟨g₁.a, g₁.b, 0⟩ * ⟨0, 0, g₂.c⟩ := by
        ext <;> simp only [ut3_mul_a, ut3_mul_b, ut3_mul_c, ha, hb] <;> ring
      rw [hg1, hg2] at h
      dsimp only at h
      rw [map_mul, map_mul, fiberCompAut_mul, fiberCompAut_mul] at h
      have hw := congrArg (fun f : heisEt.Fiber x => heisToHom f wB) h
      let q₁ : heisEt.Fiber x := fiberCompAut q₀ (heisAut ⟨g₁.a, g₁.b, 0⟩)
      have hw' : heisToHom (fiberCompAut q₁ (heisAut ⟨0, 0, g₁.c⟩)) wB =
          heisToHom (fiberCompAut q₁ (heisAut ⟨0, 0, g₂.c⟩)) wB := hw
      simp only [fiberCompAut_apply, heisAut_00c_wB, map_mul, map_pow] at hw'
      have hζ_q1 : heisToHom q₁ (algebraMap K0 HeisB zeta3K0) = zeta3 := by
        change heisToHom q₁ (algebraMap line.R HeisB (algebraMap K0 line.R zeta3K0)) = _
        rw [heisToHom_commutes, Sol.commutes]; rfl
      rw [hζ_q1] at hw'
      exact zeta3_zmod_pow_inj (mul_right_cancel₀ (heis_fiber_wB_ne_zero q₁) hw')
    ext <;> assumption
  · intro q
    have hu_pow : (heisToHom q uB / heisToHom q₀ uB) ^ 3 = 1 := by
      have h1 : (heisToHom q uB) ^ 3 = x (poleUnit poles false).val := by
        rw [← map_pow, uB_pow_three]; exact heisToHom_commutes q _
      have h0 : (heisToHom q₀ uB) ^ 3 = x (poleUnit poles false).val := by
        rw [← map_pow, uB_pow_three]; exact heisToHom_commutes q₀ _
      rw [div_pow, h1, h0, div_self]
      exact ((poleUnit poles false).isUnit.map x.toRingHom).ne_zero
    obtain ⟨a, ha⟩ := eq_zeta3_pow_zmod hu_pow
    have hv_pow : (heisToHom q vB / heisToHom q₀ vB) ^ 3 = 1 := by
      have h1 : (heisToHom q vB) ^ 3 = x (-(poleUnit poles true).val) := by
        rw [← map_pow, vB_pow_three]; exact heisToHom_commutes q _
      have h0 : (heisToHom q₀ vB) ^ 3 = x (-(poleUnit poles true).val) := by
        rw [← map_pow, vB_pow_three]; exact heisToHom_commutes q₀ _
      rw [div_pow, h1, h0, div_self]
      exact ((poleUnit poles true).isUnit.neg.map x.toRingHom).ne_zero
    obtain ⟨b, hb⟩ := eq_zeta3_pow_zmod hv_pow
    let q₁ : heisEt.Fiber x := fiberCompAut q₀ (heisAut ⟨a, b, 0⟩)
    have hζ_q0 : heisToHom q₀ (algebraMap K0 HeisB zeta3K0) = zeta3 := by
      change heisToHom q₀ (algebraMap line.R HeisB (algebraMap K0 line.R zeta3K0)) = _
      rw [heisToHom_commutes, Sol.commutes]; rfl
    have hqu : heisToHom q₁ uB = heisToHom q uB := by
      rw [show q₁ = fiberCompAut q₀ (heisAut ⟨a, b, 0⟩) from rfl,
        fiberCompAut_apply, heisAut_apply_uB, map_mul, map_pow, hζ_q0]
      exact ((div_eq_iff (heis_fiber_uB_ne_zero q₀)).mp ha).symm
    have hqv : heisToHom q₁ vB = heisToHom q vB := by
      rw [show q₁ = fiberCompAut q₀ (heisAut ⟨a, b, 0⟩) from rfl,
        fiberCompAut_apply, heisAut_apply_vB, map_mul, map_pow, hζ_q0]
      exact ((div_eq_iff (heis_fiber_vB_ne_zero q₀)).mp hb).symm
    have hqA2 : ∀ z : HeisA2, heisToHom q₁ (algebraMap HeisA2 HeisB z) =
        heisToHom q (algebraMap HeisA2 HeisB z) := by
      have heq : (heisToHom q₁).comp (algebraMap HeisA2 HeisB) =
          (heisToHom q).comp (algebraMap HeisA2 HeisB) := by
        apply AdjoinRoot.ringHom_ext _ (show ((heisToHom q₁).comp (algebraMap HeisA2 HeisB)) heisE2.root =
          ((heisToHom q).comp (algebraMap HeisA2 HeisB)) heisE2.root from hqv)
        apply AdjoinRoot.ringHom_ext _ (show (((heisToHom q₁).comp (algebraMap HeisA2 HeisB)).comp
          (algebraMap HeisA1 HeisA2)) heisE1.root =
          (((heisToHom q).comp (algebraMap HeisA2 HeisB)).comp (algebraMap HeisA1 HeisA2)) heisE1.root from hqu)
        ext r
        change heisToHom q₁ (algebraMap line.R HeisB r) = heisToHom q (algebraMap line.R HeisB r)
        exact (heisToHom_commutes q₁ r).trans (heisToHom_commutes q r).symm
      exact fun z => DFunLike.congr_fun heq z
    have hw_pow : (heisToHom q wB / heisToHom q₁ wB) ^ 3 = 1 := by
      have h1 : (heisToHom q wB) ^ 3 = heisToHom q (algebraMap HeisA2 HeisB heisBaseUnit.val) := by
        rw [← map_pow, show wB ^ 3 = algebraMap HeisA2 HeisB heisBaseUnit.val from heisE3.root_pow]
      have h0 : (heisToHom q₁ wB) ^ 3 = heisToHom q₁ (algebraMap HeisA2 HeisB heisBaseUnit.val) := by
        rw [← map_pow, show wB ^ 3 = algebraMap HeisA2 HeisB heisBaseUnit.val from heisE3.root_pow]
      rw [div_pow, h1, h0, hqA2, div_self]
      rw [← hqA2, ← h0]
      exact pow_ne_zero 3 (heis_fiber_wB_ne_zero q₁)
    obtain ⟨c, hc⟩ := eq_zeta3_pow_zmod hw_pow
    refine ⟨⟨a, b, c⟩, ?_⟩
    have hsplit : (⟨a, b, c⟩ : UT3) = ⟨a, b, 0⟩ * ⟨0, 0, c⟩ := by
      ext <;> simp only [ut3_mul_a, ut3_mul_b, ut3_mul_c] <;> ring
    dsimp only
    rw [hsplit, map_mul, fiberCompAut_mul]
    apply sol_heis_algHom_ext
    · rw [fiberCompAut_apply, show heisAut ⟨0, 0, c⟩ uB = uB by rw [heisAut_apply_uB]; simp, hqu]
    · rw [fiberCompAut_apply, show heisAut ⟨0, 0, c⟩ vB = vB by rw [heisAut_apply_vB]; simp, hqv]
    · rw [fiberCompAut_apply, heisAut_00c_wB, map_mul, map_pow]
      have hζ_q1 : heisToHom q₁ (algebraMap K0 HeisB zeta3K0) = zeta3 := by
        change heisToHom q₁ (algebraMap line.R HeisB (algebraMap K0 line.R zeta3K0)) = _
        rw [heisToHom_commutes, Sol.commutes]; rfl
      rw [hζ_q1]
      exact ((div_eq_iff (heis_fiber_wB_ne_zero q₁)).mp hc).symm

lemma tr_fiberCompAut {x y : Sol ιK0 line.R} (p : ProPath x y) (q : heisEt.Fiber x)
    (e : HeisB ≃ₐ[line.R] HeisB) :
    heisEt.tr p (fiberCompAut q e) = fiberCompAut (heisEt.tr p q) e := by
  let e_et : heisEt →ₐ[line.R] heisEt := e.toAlgHom
  have hcomp : heisEt.tr p (q.comp e_et) = (heisEt.tr p q).comp e_et :=
    FinEt.tr_comp e_et p q
  exact hcomp

lemma strictly_upper_tri_prod_three {M₀ M₁ M₂ : Matrix (Fin 3) (Fin 3) (ZMod 3)}
    (h0 : ∀ i j : Fin 3, j ≤ i → M₀ i j = 0)
    (h1 : ∀ i j : Fin 3, j ≤ i → M₁ i j = 0)
    (h2 : ∀ i j : Fin 3, j ≤ i → M₂ i j = 0) :
    M₀ * M₁ * M₂ = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Matrix.mul_apply]
  have hsum0 : ∑ m : Fin 3, M₀ i m * M₁ m k = 0 ∨ M₂ k j = 0 := by
    by_cases hkj : j ≤ k
    · exact Or.inr (h2 k j hkj)
    · have hklt : k < j := lt_of_not_ge hkj
      left
      refine Finset.sum_eq_zero fun m _ => ?_
      by_cases hmi : m ≤ i
      · rw [h0 i m hmi, zero_mul]
      · have him : i < m := lt_of_not_ge hmi
        by_cases hkm : k ≤ m
        · rw [h1 m k hkm, mul_zero]
        · have hmk : m < k := lt_of_not_ge hkm
          omega
  rcases hsum0 with h | h <;> simp [h]

theorem c_cocycle_ne_zero : c_cocycle ≠ 0 := by
  -- 1. Build p₀ ∈ heisEt.Fiber xc fixed by catalanSigma
  obtain ⟨v₀, hv₀⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 3 - Polynomial.C (2 : ℂ) : Polynomial ℂ) (by
    have hnat : (Polynomial.X ^ 3 - Polynomial.C (2 : ℂ) : Polynomial ℂ).natDegree = 3 :=
      Polynomial.natDegree_X_pow_sub_C
    rw [Polynomial.degree_eq_natDegree (by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hnat; omega), hnat]
    decide)
  have hv₀_pow : v₀ ^ 3 = 2 := by simpa [Polynomial.IsRoot.def, sub_eq_zero] using hv₀
  obtain ⟨w₀, hw₀⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 3 - Polynomial.C zeta3 : Polynomial ℂ) (by
    have hnat : (Polynomial.X ^ 3 - Polynomial.C zeta3 : Polynomial ℂ).natDegree = 3 :=
      Polynomial.natDegree_X_pow_sub_C
    rw [Polynomial.degree_eq_natDegree (by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hnat; omega), hnat]
    decide)
  have hw₀_pow : w₀ ^ 3 = zeta3 := by simpa [Polynomial.IsRoot.def, sub_eq_zero] using hw₀
  letI : Algebra line.R ℂ := xc.toRingHom.toAlgebra
  let p0₁ : HeisA1 →ₐ[line.R] ℂ :=
    liftA1 (-1 : ℂ) (by
      change (-1 : ℂ) ^ 3 = xc (poleUnit poles false).val
      rw [poleUnit_val, map_sub, xc_t, Sol.commutes, poles_false, map_zero, sub_zero]
      norm_num)
  let p0₂ : HeisA2 →ₐ[line.R] ℂ :=
    liftA2 p0₁ v₀ (by
      rw [p0₁.commutes]
      change v₀ ^ 3 = xc (-(poleUnit poles true).val)
      rw [map_neg, poleUnit_val, map_sub, xc_t, Sol.commutes, poles_true, map_one, hv₀_pow]
      norm_num)
  have hw₀_eq : w₀ ^ 3 = p0₂ heisBaseUnit.val := by
    have hp2_u : p0₂ u2 = -1 := by
      dsimp only [p0₂, u2]
      rw [liftA2_algebraMap]
      exact liftA1_u1 _ _
    have hp2_ζ : p0₂ (algebraMap K0 HeisA2 zeta3K0) = zeta3 := by
      change p0₂ (algebraMap line.R HeisA2 (algebraMap K0 line.R zeta3K0)) = _
      rw [p0₂.commutes]; change xc (algebraMap K0 line.R zeta3K0) = _; rw [Sol.commutes]; rfl
    have hA2 : heisBaseUnit.val * (1 - algebraMap K0 HeisA2 zeta3K0 ^ 2 * u2) =
        1 - algebraMap K0 HeisA2 zeta3K0 * u2 := by
      dsimp [heisBaseUnit]
      change isUnit_one_sub_zeta3_u2.unit.val * (isUnit_one_sub_zeta3_sq_u2.unit⁻¹).val *
        isUnit_one_sub_zeta3_sq_u2.unit.val = _
      rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]; rfl
    have hmap := congrArg p0₂ hA2
    simp only [map_mul, map_sub, map_one, map_pow, hp2_u, hp2_ζ] at hmap
    have hd : 1 - zeta3 ^ 2 * (-1 : ℂ) ≠ 0 := by
      intro h0
      have h1 : zeta3 = 0 := by linear_combination -h0 + zeta3_sq_add
      have h3 := zeta3_cubed; rw [h1] at h3; norm_num at h3
    apply mul_right_cancel₀ hd
    calc w₀ ^ 3 * (1 - zeta3 ^ 2 * (-1 : ℂ))
        = zeta3 * (1 - zeta3 ^ 2 * (-1 : ℂ)) := by rw [hw₀_pow]
      _ = zeta3 + zeta3 ^ 3 := by ring
      _ = zeta3 + 1 := by rw [zeta3_cubed]
      _ = 1 - zeta3 * (-1 : ℂ) := by ring
      _ = p0₂ heisBaseUnit.val * (1 - zeta3 ^ 2 * (-1 : ℂ)) := hmap.symm
  let p₀ : heisEt.Fiber xc := heisToFiber ⟨(liftB p0₂ w₀ hw₀_eq).toRingHom, (liftB p0₂ w₀ hw₀_eq).commutes⟩
  have hp₀_u : heisToHom p₀ uB = -1 := by
    change liftB p0₂ w₀ hw₀_eq uB = -1
    dsimp only [p0₂]
    rw [liftB_uB]
    exact liftA1_u1 _ _
  have hp₀_v : heisToHom p₀ vB = v₀ := liftB_vB p0₁ v₀ _ w₀ hw₀_eq
  have hp₀_w : heisToHom p₀ wB = w₀ := liftB_wB p0₂ w₀ hw₀_eq
  have hp₀_fix : Sol.conj catalanSigma catalanSigma_xc p₀ = p₀ := by
    apply sol_heis_algHom_ext
    · change catalanSigma (heisToHom p₀ uB) = heisToHom p₀ uB; rw [hp₀_u, map_neg, map_one]
    · change catalanSigma (heisToHom p₀ vB) = heisToHom p₀ vB
      rw [hp₀_v]; exact catalanSigma_two 1 v₀ hv₀_pow
    · change catalanSigma (heisToHom p₀ wB) = heisToHom p₀ wB; rw [hp₀_w]
      have hw9 : w₀ ^ (3 ^ 2) = 1 := by
        rw [show 3 ^ 2 = 3 * 3 by decide, pow_mul, hw₀_pow, zeta3_cubed]
      exact catalanSigma_mu 2 w₀ hw9
  -- 2. Transport p₀ to q₀ at yc, show heisEt.tr δ q₀ ≠ q₀
  let q₀ : heisEt.Fiber yc := heisEt.tr (.of gammaPath) p₀
  have hrel : ProPath.GalRel catalanSigma (.of gammaPath) (ProPath.galK xPt yPt σGK (.of gammaPath)) :=
    ProPath.galK_rel xPt yPt σGK (.of gammaPath) rfl
  have hconj := hrel.tr_conj heisEt p₀
  rw [hp₀_fix] at hconj
  have htrδ : heisEt.tr δ q₀ = Sol.conj catalanSigma catalanSigma_yc q₀ := by
    dsimp [δ, q₀]
    rw [FinEt.tr_trans, FinEt.tr_symm, Equiv.symm_apply_apply, hconj]
  have hq₀_move : catalanSigma (heisToHom q₀ wB) ≠ heisToHom q₀ wB := by
    intro hfix
    have hqu_pow : (heisToHom q₀ uB / (-I)) ^ 3 = 1 := by
      have h1 : (heisToHom q₀ uB) ^ 3 = I := by
        rw [← map_pow, uB_pow_three, heisToHom_commutes, poleUnit_val, map_sub, yc_t, Sol.commutes,
          poles_false, map_zero, sub_zero]
      have h2 : (-I : ℂ) ^ 3 = I := by
        calc (-I : ℂ) ^ 3 = -(I * I ^ 2) := by ring
          _ = I := by rw [I_sq]; ring
      rw [div_pow, h1, h2, div_self Complex.I_ne_zero]
    obtain ⟨r, hr⟩ := eq_zeta3_pow_zmod hqu_pow
    let a : ZMod 3 := -r
    have hstep (k : ℕ) : catalanSigma (heisToHom (fiberCompAut q₀ (X_aut ^ k)) wB) =
        heisToHom (fiberCompAut q₀ (X_aut ^ k)) wB := by
      induction k with
      | zero => simpa [fiberCompAut_one] using hfix
      | succ k ih =>
        let qk : heisEt.Fiber yc := fiberCompAut q₀ (X_aut ^ k)
        have hqk_u : catalanSigma (heisToHom qk uB) = heisToHom qk uB := by
          have h1 : (heisToHom qk uB) ^ 3 = I := by
            rw [← map_pow, uB_pow_three, heisToHom_commutes, poleUnit_val, map_sub, yc_t, Sol.commutes,
              poles_false, map_zero, sub_zero]
          exact catalanSigma_I_pow_root 1 h1
        have hqk_v : catalanSigma (heisToHom qk vB) = heisToHom qk vB := by
          have h1 : (heisToHom qk vB) ^ 3 = 1 - I := by
            rw [← map_pow, vB_pow_three, heisToHom_commutes, map_neg, poleUnit_val, map_sub, yc_t,
              Sol.commutes, poles_true, map_one]
            ring
          exact catalanSigma_1mI 1 _ h1
        have hqkv_inv : heisToHom qk isUnit_vB.unit⁻¹.val = (heisToHom qk vB)⁻¹ := by
          apply mul_right_cancel₀ (heis_fiber_vB_ne_zero qk)
          rw [← map_mul, show isUnit_vB.unit⁻¹.val * vB = 1 from isUnit_vB.unit.inv_mul,
            map_one, inv_mul_cancel₀ (heis_fiber_vB_ne_zero qk)]
        have hqk_ζ : heisToHom qk (algebraMap K0 HeisB zeta3K0) = zeta3 := by
          change heisToHom qk (algebraMap line.R HeisB (algebraMap K0 line.R zeta3K0)) = _
          rw [heisToHom_commutes, Sol.commutes]; rfl
        have hsucc : heisToHom (fiberCompAut q₀ (X_aut ^ (k + 1))) wB =
            (1 - zeta3 ^ 2 * heisToHom qk uB) * (heisToHom qk vB)⁻¹ * heisToHom qk wB := by
          rw [pow_succ, fiberCompAut_mul, fiberCompAut_apply]
          change heisToHom qk (X_hom wB) = _
          rw [X_hom_w, map_mul, map_mul, map_sub, map_one, map_mul, map_pow, hqk_ζ, hqkv_inv]
        rw [hsucc, map_mul, map_mul, map_sub, map_one, map_mul, map_pow, map_inv₀,
          catalanSigma_K0 zeta3 zeta3_mem_K0, hqk_u, hqk_v, ih]
    let q₁ : heisEt.Fiber yc := fiberCompAut q₀ (X_aut ^ a.val)
    have hq₁_u : heisToHom q₁ uB = -I := by
      have ha' : X_aut ^ a.val = heisAut ⟨a, 0, 0⟩ := by
        change X_aut ^ a.val = Z_aut ^ (0 : ZMod 3).val * Y_aut ^ (0 : ZMod 3).val * X_aut ^ a.val
        simp [ZMod.val_zero]
      change heisToHom (fiberCompAut q₀ (X_aut ^ a.val)) uB = -I
      rw [ha', fiberCompAut_apply, heisAut_apply_uB, map_mul, map_pow]
      have hζ_q0 : heisToHom q₀ (algebraMap K0 HeisB zeta3K0) = zeta3 := by
        change heisToHom q₀ (algebraMap line.R HeisB (algebraMap K0 line.R zeta3K0)) = _
        rw [heisToHom_commutes, Sol.commutes]; rfl
      rw [hζ_q0, (div_eq_iff (neg_ne_zero.mpr Complex.I_ne_zero)).mp hr]
      calc zeta3 ^ a.val * (zeta3 ^ r.val * -I)
          = (zeta3 ^ a.val * zeta3 ^ r.val) * -I := by ring
        _ = zeta3 ^ (a.val + r.val) * -I := by rw [pow_add]
        _ = 1 * -I := by
          have hdiv : 3 ∣ a.val + r.val := Nat.dvd_of_mod_eq_zero (by rw [← ZMod.val_add]; simp [a])
          obtain ⟨m, hm⟩ := hdiv
          rw [hm, pow_mul, zeta3_cubed, one_pow]
        _ = -I := one_mul _
    have hq₁_w3 : (heisToHom q₁ wB) ^ 3 = alphaI := by
      have hmul := congrArg (heisToHom q₁) wB_pow_three
      have hζ_q1 : heisToHom q₁ (algebraMap K0 HeisB zeta3K0) = zeta3 := by
        change heisToHom q₁ (algebraMap line.R HeisB (algebraMap K0 line.R zeta3K0)) = _
        rw [heisToHom_commutes, Sol.commutes]; rfl
      simp only [map_mul, map_sub, map_one, map_pow, hζ_q1, hq₁_u] at hmul
      rw [show (1 - zeta3 ^ 2 * (-I)) = 1 + I * zeta3 ^ 2 by ring,
        show (1 - zeta3 * (-I)) = 1 + I * zeta3 by ring] at hmul
      unfold alphaI
      exact (eq_div_iff one_add_I_zeta3_sq_ne_zero).mpr hmul
    exact catalanSigma_alpha (heisToHom q₁ wB) hq₁_w3 (hstep a.val)
  have htr_ne : heisEt.tr δ q₀ ≠ q₀ := by
    intro h
    rw [htrδ] at h
    exact hq₀_move (DFunLike.congr_fun (congrArg (fun f : heisEt.Fiber yc => heisToHom f) h) wB)
  -- 3. Factor through φ : ProPath yc yc → UT3 and ρ : TWords (ZMod 3) Bool 2 → Matrix
  let φ : ProPath yc yc → UT3 := fun p => (heisFiberEquiv q₀).symm (heisEt.tr p q₀)
  have hφ_eq (p : ProPath yc yc) : heisEt.tr p q₀ = fiberCompAut q₀ (heisAut (φ p)) :=
    ((heisFiberEquiv q₀).apply_symm_apply _).symm
  have hφ_ne1 : φ δ ≠ 1 := by
    intro h1
    apply htr_ne
    rw [hφ_eq δ, h1, map_one, fiberCompAut_one]
  have hφ_refl : φ (.refl yc) = 1 := by
    apply (heisFiberEquiv q₀).injective
    change fiberCompAut q₀ (heisAut (φ (.refl yc))) = fiberCompAut q₀ (heisAut 1)
    rw [← hφ_eq, FinEt.tr_refl, map_one]
    exact (fiberCompAut_one q₀).symm
  have hφ_trans (p q : ProPath yc yc) : φ (p.trans q) = φ q * φ p := by
    apply (heisFiberEquiv q₀).injective
    have h1 := hφ_eq (p.trans q)
    have h2 : heisEt.tr (p.trans q) q₀ = heisEt.tr q (heisEt.tr p q₀) := heisEt.tr_trans p q q₀
    rw [h2, hφ_eq p, tr_fiberCompAut, hφ_eq q, ← fiberCompAut_mul, ← map_mul] at h1
    change fiberCompAut q₀ (heisAut (φ (p.trans q))) = fiberCompAut q₀ (heisAut (φ q * φ p))
    exact h1.symm
  have hφ_cont : Continuous φ :=
    ((heisEt.lc yc yc q₀).comp (heisFiberEquiv q₀).symm).continuous
  let g₀ := ut3ToMat (φ (.of (bBasis.gen yc false)))
  let g₁ := ut3ToMat (φ (.of (bBasis.gen yc true)))
  let N : Bool → Matrix (Fin 3) (Fin 3) (ZMod 3) := fun b => if b then g₁ - 1 else g₀ - 1
  have hN_tri (b : Bool) (i j : Fin 3) (hji : j ≤ i) : N b i j = 0 := by
    have hdiag (g : UT3) (i j : Fin 3) (hji : j ≤ i) : (ut3ToMat g - 1) i j = 0 := by
      fin_cases i <;> fin_cases j <;> simp at hji ⊢ <;> simp [ut3ToMat]
    cases b
    · exact hdiag _ i j hji
    · exact hdiag _ i j hji
  have hN_nil (l : List Bool) (hl : 2 < l.length) : (l.map N).prod = 0 := by
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨d, l'⟩⟩⟩
    · simp at hl
    · simp at hl
    · simp at hl
    · simp only [List.map_cons, List.prod_cons, ← mul_assoc]
      rw [strictly_upper_tri_prod_three (hN_tri a) (hN_tri b) (hN_tri d), zero_mul]
  let ρ : TWords (ZMod 3) Bool 2 →ₐ[ZMod 3] Matrix (Fin 3) (Fin 3) (ZMod 3) :=
    Series.eval N hN_nil
  have hmat_eq (p : ProPath yc yc) : ut3ToMat (φ p) = ρ (bBasis.proBetti (ZMod 3) 2 p) := by
    induction p using ProPath.induction with
    | closed =>
      have h1 : Continuous (fun q : ProPath yc yc => ut3ToMat (φ q)) :=
        continuous_of_discreteTopology.comp hφ_cont
      have h2 : Continuous (fun q : ProPath yc yc => ρ (bBasis.proBetti (ZMod 3) 2 q)) :=
        continuous_of_discreteTopology.comp bBasis.continuous_proBetti
      exact isClosed_eq h1 h2
    | of γ =>
      let F1 : FundamentalGroup (Sol ιK0 line.R) yc →* Matrix (Fin 3) (Fin 3) (ZMod 3) :=
        { toFun := fun g => ut3ToMat (φ (.of g))
          map_one' := by rw [FundamentalGroup.one_def, ProPath.of_refl, hφ_refl, map_one]
          map_mul' := fun g₁ g₂ => by
            rw [FundamentalGroup.mul_def, ProPath.of_trans, hφ_trans, map_mul] }
      let F2 : FundamentalGroup (Sol ιK0 line.R) yc →* Matrix (Fin 3) (Fin 3) (ZMod 3) :=
        { toFun := fun g => ρ (bBasis.proBetti (ZMod 3) 2 (.of g))
          map_one' := by
            rw [FundamentalGroup.one_def, ProPath.of_refl, PathBasis.proBetti_refl, map_one]
          map_mul' := fun g₁ g₂ => by
            rw [FundamentalGroup.mul_def, ProPath.of_trans, PathBasis.proBetti_trans, map_mul] }
      have hgen (i : Bool) : F1 (bBasis.gen yc i) = F2 (bBasis.gen yc i) := by
        dsimp [F1, F2]
        rw [PathBasis.proBetti_of, PathBasis.betti_gen]
        simp only [ρ, map_add, map_one, Series.eval_X]
        cases i <;> simp [N, g₀, g₁]
      exact DFunLike.congr_fun (bBasis.hom_ext hgen) γ
  have hδ_mat := hmat_eq δ
  have hc0 : c_cocycle ≠ 0 := by
    intro hc
    have hδ1 : bBasis.proBetti ℤ_[3] 2 δ = 1 := by
      rw [proBetti_δ, hc, zero_smul, add_zero]
    have hmod : bBasis.proBetti (ZMod 3) 2 δ = 1 := by
      have h2 := bBasis.map_proBetti (n := 2) (ZHat.continuous_mod 3) δ
      have h3 : Series.map PadicInt.toZMod (bBasis.proBetti ℤ_[3] 2 δ) =
          bBasis.proBetti (ZMod 3) 2 δ := by
        rw [← h2, ← bBasis.map_proBetti (n := 2) (ZHat.continuous_proj p3)]
        ext l hl
        simp only [Series.map_apply]
        exact (ZHat.mod_prime p3 _).symm
      rw [← h3, hδ1, map_one]
    rw [hmod, map_one] at hδ_mat
    exact hφ_ne1 (ut3ToMat_injective (hδ_mat.trans (map_one ut3ToMat).symm))
  exact hc0

end HeisTower

end OAI.NumberTheory.Transcendence.Catalan
