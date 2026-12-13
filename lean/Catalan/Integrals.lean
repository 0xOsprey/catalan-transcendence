module

public import OAI.NumberTheory.Transcendence.Catalan.Mod109
public import OAI.NumberTheory.Transcendence.Curves.Integrals.Basic
public import OAI.NumberTheory.Transcendence.Curves.Integrals.Pole
public import OAI.NumberTheory.Transcendence.Curves.Integrals.Line
public import OAI.NumberTheory.Transcendence.Curves.Integrals.Piecewise
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.NumberTheory.LSeries.RiemannZeta

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Catalan

open Complex IntermediateField Curves Analytic Topology Filter

/-- Catalan's constant $G = \sum_{n=0}^{\infty} \frac{(-1)^n}{(2n+1)^2}$. -/
def catalanConstant : ℝ :=
  ∑' n : ℕ, (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) ^ 2

/-- The punctures $\{0, 1\} \subset K_0$. -/
def poles : Bool ↪ K0 where
  toFun b := if b then 1 else 0
  inj' a b h := by cases a <;> cases b <;> simp_all

@[simp] theorem poles_false : poles false = 0 := rfl
@[simp] theorem poles_true : poles true = 1 := rfl

abbrev line : Line K0 := poleLine poles

abbrev incK0 : K0 →+* ℂ := K0.val

abbrev pℂ : Bool ↪ ℂ := poleMap poles incK0

@[simp] theorem pℂ_false : pℂ false = 0 := by
  change incK0 (poles false) = 0
  rw [poles_false, map_zero]

@[simp] theorem pℂ_true : pℂ true = 1 := by
  change incK0 (poles true) = 1
  rw [poles_true, map_one]

theorem neg_one_mem_poleDomain : (-1 : ℂ) ∈ poleDomain pℂ := by
  rw [mem_poleDomain]
  intro b; cases b <;> simp; norm_num

theorem I_mem_poleDomain : I ∈ poleDomain pℂ := by
  rw [mem_poleDomain]
  intro b; cases b
  · simp
  · simp; intro h
    have := congrArg Complex.im h
    simp at this

def ptNegOne : poleDomain pℂ := ⟨-1, neg_one_mem_poleDomain⟩
def ptI : poleDomain pℂ := ⟨I, I_mem_poleDomain⟩

/-- Straight-line parametrization $\gamma_{\mathrm{raw}}(w) = -1 + w(1 + i)$. -/
def straightMap (w : ℂ) : ℂ := -1 + w * (1 + I)

theorem straightMap_mem_poleDomain {w : ℂ} (hw : |w.im| < 1 / 4) :
    straightMap w ∈ poleDomain pℂ := by
  rw [mem_poleDomain]
  intro b
  cases b
  · simp only [pℂ_false, straightMap]
    intro h
    have h1 : w * (1 + I) = 1 := by linear_combination h
    have h2 : (1 + I) * (1 - I) = (2 : ℂ) := by
      have : (1 + I) * (1 - I) = 1 - I ^ 2 := by ring
      rw [this, I_sq]; norm_num
    have hw_eq : w = (1 - I) / 2 := by
      calc w = w * ((1 + I) * (1 - I)) / 2 := by rw [h2]; ring
        _ = (w * (1 + I)) * (1 - I) / 2 := by ring
        _ = (1 - I) / 2 := by rw [h1]; ring
    have him := congrArg Complex.im hw_eq
    simp at him
    linarith [abs_nonneg w.im, neg_abs_le w.im]
  · simp only [pℂ_true, straightMap]
    intro h
    have h1 : w * (1 + I) = 2 := by linear_combination h
    have h2 : (1 + I) * (1 - I) = (2 : ℂ) := by
      have : (1 + I) * (1 - I) = 1 - I ^ 2 := by ring
      rw [this, I_sq]; norm_num
    have hw_eq : w = 1 - I := by
      calc w = w * ((1 + I) * (1 - I)) / 2 := by rw [h2]; ring
        _ = (w * (1 + I)) * (1 - I) / 2 := by ring
        _ = 1 - I := by rw [h1]; ring
    have him := congrArg Complex.im hw_eq
    simp at him
    linarith [abs_nonneg w.im, neg_abs_le w.im]

def straightDom (w : ℂ) (hw : |w.im| < 1 / 4) : poleDomain pℂ :=
  ⟨straightMap w, straightMap_mem_poleDomain hw⟩

def gammaDom : Path ptNegOne ptI where
  toFun s := straightDom (s : ℂ) (by simp)
  continuous_toFun := by
    apply Continuous.subtype_mk
    unfold straightMap
    fun_prop
  source' := by ext; simp [straightDom, straightMap, ptNegOne]
  target' := by ext; simp [straightDom, straightMap, ptI]

/-! ## Weight-1 integrals along gammaDom -/

theorem integral_w0 :
    iteratedIntegral (.mk gammaDom) [poleForm pℂ false] = -(Real.pi * I / 2) := by
  let l : unitInterval → ℂ := fun s => Complex.log (-straightMap (s : ℂ))
  have hslit (s : unitInterval) : -straightMap (s : ℂ) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_cases hs : (s : ℝ) = 1
    · right
      have him : (-straightMap (s : ℂ)).im = -(s : ℝ) := by
        unfold straightMap; simp
      rw [him, hs]; norm_num
    · left
      have hs_lt : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 hs
      have hre : (-straightMap (s : ℂ)).re = 1 - (s : ℝ) := by
        unfold straightMap; simp; ring
      rw [hre]; linarith
  have hl_cont : Continuous l := by
    refine Continuous.clog ?_ hslit
    unfold straightMap; fun_prop
  have hl_exp (s : unitInterval) :
      Complex.exp (l s - l 0) = ((gammaDom s : ℂ) - pℂ false) / ((gammaDom 0 : ℂ) - pℂ false) := by
    have hz := Complex.slitPlane_ne_zero (hslit s)
    have hz0 := Complex.slitPlane_ne_zero (hslit 0)
    rw [Complex.exp_sub, Complex.exp_log hz, Complex.exp_log hz0]
    have hgs : ((gammaDom s : ℂ) - pℂ false) = -(-straightMap (s : ℂ)) := by
      simp [gammaDom, straightDom]
    have hg0 : ((gammaDom 0 : ℂ) - pℂ false) = -(-straightMap ((0 : unitInterval) : ℝ)) := by
      rw [gammaDom.source]; simp [ptNegOne, straightMap]
    rw [hgs, hg0, neg_neg, neg_neg, neg_div_neg_eq]
  have h := single_pole_log pℂ false gammaDom l hl_cont hl_exp
  rw [h]
  have h1 : -straightMap ((1 : unitInterval) : ℝ) = -I := by
    simp [straightMap]
  have h0 : -straightMap ((0 : unitInterval) : ℝ) = 1 := by
    simp [straightMap]
  simp only [l, h1, h0, Complex.log_neg_I, Complex.log_one, sub_zero]
  ring

theorem log_one_sub_I :
    Complex.log (1 - I) = ((Real.log 2 / 2 : ℝ) : ℂ) - Real.pi * I / 4 := by
  have hexp : Complex.exp (((Real.log 2 / 2 : ℝ) : ℂ) - Real.pi * I / 4) = 1 - I := by
    have hre_log : Complex.exp ((Real.log 2 / 2 : ℝ) : ℂ) = Real.sqrt 2 := by
      rw [← Complex.ofReal_exp, ← Real.log_sqrt (by norm_num),
        Real.exp_log (Real.sqrt_pos.mpr (by norm_num))]
    have him_exp : Complex.exp (-(Real.pi * I / 4)) =
        ((Real.sqrt 2 / 2 : ℝ) : ℂ) - ((Real.sqrt 2 / 2 : ℝ) : ℂ) * I := by
      have h1 : -(Real.pi * I / 4) = ((-Real.pi / 4 : ℝ) : ℂ) * I := by push_cast; ring
      rw [h1, Complex.exp_mul_I]
      have hc : Complex.cos ((-Real.pi / 4 : ℝ) : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_cos, show -Real.pi / 4 = -(Real.pi / 4) by ring,
          Real.cos_neg, Real.cos_pi_div_four]
      have hs : Complex.sin ((-Real.pi / 4 : ℝ) : ℂ) = -((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_sin, show -Real.pi / 4 = -(Real.pi / 4) by ring,
          Real.sin_neg, Real.sin_pi_div_four, Complex.ofReal_neg]
      rw [hc, hs]; ring
    rw [sub_eq_add_neg, Complex.exp_add, hre_log, him_exp]
    have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      norm_cast; exact Real.mul_self_sqrt (by norm_num)
    push_cast
    linear_combination (1 - I) * hsq / 2
  have him_eq : (((Real.log 2 / 2 : ℝ) : ℂ) - Real.pi * I / 4).im = -Real.pi / 4 := by
    rw [Complex.sub_im, Complex.ofReal_im, zero_sub, Complex.div_ofNat_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have him_gt : -Real.pi < (((Real.log 2 / 2 : ℝ) : ℂ) - Real.pi * I / 4).im := by
    rw [him_eq]; linarith [Real.pi_pos]
  have him_le : (((Real.log 2 / 2 : ℝ) : ℂ) - Real.pi * I / 4).im ≤ Real.pi := by
    rw [him_eq]; linarith [Real.pi_pos]
  rw [← hexp, Complex.log_exp him_gt him_le]

theorem integral_w1 :
    iteratedIntegral (.mk gammaDom) [poleForm pℂ true] =
      -((Real.log 2 / 2 : ℝ) : ℂ) - Real.pi * I / 4 := by
  let l : unitInterval → ℂ := fun s => Complex.log (1 - straightMap (s : ℂ))
  have hslit (s : unitInterval) : 1 - straightMap (s : ℂ) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    left
    have hre : (1 - straightMap (s : ℂ)).re = 2 - (s : ℝ) := by
      unfold straightMap; simp; ring
    rw [hre]
    linarith [s.2.2]
  have hl_cont : Continuous l := by
    refine Continuous.clog ?_ hslit
    unfold straightMap; fun_prop
  have hl_exp (s : unitInterval) :
      Complex.exp (l s - l 0) = ((gammaDom s : ℂ) - pℂ true) / ((gammaDom 0 : ℂ) - pℂ true) := by
    have hz := Complex.slitPlane_ne_zero (hslit s)
    have hz0 := Complex.slitPlane_ne_zero (hslit 0)
    rw [Complex.exp_sub, Complex.exp_log hz, Complex.exp_log hz0]
    have hgs : ((gammaDom s : ℂ) - pℂ true) = -(1 - straightMap (s : ℂ)) := by
      simp [gammaDom, straightDom]
    have hg0 : ((gammaDom 0 : ℂ) - pℂ true) = -(1 - straightMap ((0 : unitInterval) : ℝ)) := by
      rw [gammaDom.source]; simp [ptNegOne, straightMap]; norm_num
    rw [hgs, hg0, neg_div_neg_eq]
  have h := single_pole_log pℂ true gammaDom l hl_cont hl_exp
  rw [h]
  have h1 : 1 - straightMap ((1 : unitInterval) : ℝ) = 1 - I := by
    simp [straightMap]
  have h0 : 1 - straightMap ((0 : unitInterval) : ℝ) = 2 := by
    simp [straightMap]; norm_num
  simp only [l, h1, h0]
  have hlog2 : Complex.log (2 : ℂ) = (Real.log 2 : ℂ) := by
    rw [← Complex.ofReal_ofNat, Complex.ofReal_log (by norm_num)]
  rw [hlog2, log_one_sub_I]
  push_cast
  ring

/-! ## Dilogarithm and weight-2 integral along gammaDom -/

/-- The dilogarithm $\mathrm{Li}_2(z) = \sum_{n=0}^\infty \frac{z^{n+1}}{(n+1)^2}$. -/
def Li2 (z : ℂ) : ℂ :=
  ∑' n : ℕ, z ^ (n + 1) / ((n + 1 : ℂ) ^ 2)

theorem summable_Li2_deriv_term {w : ℂ} (hw : ‖w‖ < 1) :
    Summable (fun n : ℕ => w ^ n / (n + 1 : ℂ)) := by
  refine .of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg w) hw) (fun n => ?_)
  rw [norm_div, norm_pow]
  have hden : (1 : ℝ) ≤ ‖(n + 1 : ℂ)‖ := by
    rw [show (n + 1 : ℂ) = ((n + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
    exact_mod_cast Nat.succ_pos n
  exact div_le_self (pow_nonneg (norm_nonneg w) n) hden

theorem summable_Li2_closedBall {w : ℂ} (hw : ‖w‖ ≤ 1) :
    Summable (fun n : ℕ => w ^ (n + 1) / ((n + 1 : ℂ) ^ 2)) := by
  have hzeta0 : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2)) := hasSum_zeta_two.summable
  have hzeta : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
    have h1 := (summable_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2)) 1).mpr hzeta0
    simpa [Nat.cast_add, Nat.cast_one] using h1
  refine .of_norm_bounded hzeta (fun n => ?_)
  rw [norm_div, norm_pow, norm_pow]
  have hden : ‖(n + 1 : ℂ)‖ ^ 2 = ((n : ℝ) + 1) ^ 2 := by
    rw [show (n + 1 : ℂ) = ((n + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
    push_cast; rfl
  rw [hden]
  gcongr
  exact pow_le_one₀ (norm_nonneg w) hw

theorem hasDerivAt_Li2 {z : ℂ} (hz : ‖z‖ < 1) (hz0 : z ≠ 0) :
    HasDerivAt Li2 (-Complex.log (1 - z) / z) z := by
  let r : ℝ := (‖z‖ + 1) / 2
  have hr0 : 0 < r := by positivity
  have hzr : ‖z‖ < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hsum_r : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr0.le hr1
  let f : ℕ → ℂ → ℂ := fun N w => ∑ n ∈ Finset.range N, w ^ (n + 1) / ((n + 1 : ℂ) ^ 2)
  let f' : ℕ → ℂ → ℂ := fun N w => ∑ n ∈ Finset.range N, w ^ n / (n + 1 : ℂ)
  let g' : ℂ → ℂ := fun w => ∑' n : ℕ, w ^ n / (n + 1 : ℂ)
  have hf' : TendstoUniformlyOn f' g' atTop (Metric.ball 0 r) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have htend : Tendsto (fun N : ℕ => ∑' n : ℕ, r ^ (n + N)) atTop (𝓝 0) := by
      have hsub : Tendsto (fun N : ℕ => (∑' k : ℕ, r ^ k) - ∑ k ∈ Finset.range N, r ^ k)
          atTop (𝓝 ((∑' k : ℕ, r ^ k) - ∑' k : ℕ, r ^ k)) :=
        tendsto_const_nhds.sub hsum_r.hasSum.tendsto_sum_nat
      rw [sub_self] at hsub
      refine hsub.congr (fun N => ?_)
      have hs := hsum_r.sum_add_tsum_nat_add N
      linarith
    filter_upwards [htend.eventually (gt_mem_nhds hε)] with N hN w hw
    have hw_lt : ‖w‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have hw1 : ‖w‖ < 1 := hw_lt.trans hr1
    have hsw : Summable (fun n : ℕ => w ^ n / (n + 1 : ℂ)) := summable_Li2_deriv_term hw1
    have htail : g' w - f' N w = ∑' n : ℕ, w ^ (n + N) / (((n + N : ℕ) : ℂ) + 1) := by
      have hs := hsw.sum_add_tsum_nat_add N
      dsimp [g', f']
      have h1 : (∑' n : ℕ, w ^ (n + N) / (((n + N : ℕ) : ℂ) + 1)) =
          ∑' n : ℕ, w ^ (n + N) / ((n : ℂ) + (N : ℂ) + 1) := by
        refine tsum_congr (fun n => ?_); push_cast; ring
      rw [h1]
      simpa [Nat.cast_add] using sub_eq_of_eq_add' hs.symm
    have hs_tail : Summable (fun n : ℕ => ‖w ^ (n + N) / (((n + N : ℕ) : ℂ) + 1)‖) := by
      have hs0 := (hsw.comp_injective (add_left_injective N)).norm
      refine hs0.congr (fun n => ?_); simp [Nat.cast_add]
    rw [dist_eq_norm, htail]
    calc ‖∑' n : ℕ, w ^ (n + N) / (((n + N : ℕ) : ℂ) + 1)‖
        ≤ ∑' n : ℕ, ‖w ^ (n + N) / (((n + N : ℕ) : ℂ) + 1)‖ := norm_tsum_le_tsum_norm hs_tail
      _ ≤ ∑' n : ℕ, r ^ (n + N) := by
          refine Summable.tsum_le_tsum (fun n => ?_) hs_tail (hsum_r.comp_injective (add_left_injective N))
          rw [norm_div, norm_pow]
          have hden : (1 : ℝ) ≤ ‖((n + N : ℕ) : ℂ) + 1‖ := by
            rw [show ((n + N : ℕ) : ℂ) + 1 = (((n + N + 1 : ℕ) : ℂ)) by push_cast; rfl,
              Complex.norm_natCast]
            exact_mod_cast Nat.succ_pos _
          exact (div_le_self (pow_nonneg (norm_nonneg w) _) hden).trans
            (pow_le_pow_left₀ (norm_nonneg w) hw_lt.le _)
      _ < ε := hN
  have hf_deriv : ∀ᶠ N in atTop, ∀ w ∈ Metric.ball (0 : ℂ) r, HasDerivAt (f N) (f' N w) w := by
    refine Filter.Eventually.of_forall (fun N w _ => ?_)
    dsimp [f, f']
    refine HasDerivAt.fun_sum (fun n _ => ?_)
    have hpow := (hasDerivAt_pow (n + 1) w).div_const ((n + 1 : ℂ) ^ 2)
    have hn : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    convert hpow using 1
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    field_simp
  have hfg : ∀ w ∈ Metric.ball (0 : ℂ) r, Tendsto (fun N => f N w) atTop (𝓝 (Li2 w)) := by
    intro w hw
    have hw_lt : ‖w‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hw
    exact (summable_Li2_closedBall (hw_lt.trans hr1).le).hasSum.tendsto_sum_nat
  have hd := hasDerivAt_of_tendstoUniformlyOn Metric.isOpen_ball hf' hf_deriv hfg
    (by simpa [Metric.mem_ball, dist_zero_right] using hzr)
  have hg'z : g' z = -Complex.log (1 - z) / z := by
    have htay : z * g' z = -Complex.log (1 - z) := by
      dsimp [g']
      rw [← tsum_mul_left]
      have heq : (fun n : ℕ => z * (z ^ n / (n + 1 : ℂ))) = (fun n : ℕ => z ^ (n + 1) / (n + 1 : ℂ)) := by
        ext n; ring
      rw [heq]
      exact (Complex.hasSum_taylorSeries_neg_log' hz).tsum_eq
    rw [eq_div_iff hz0, mul_comm, htay]
  exact hg'z ▸ hd

theorem Li2_continuousOn_closedBall : ContinuousOn Li2 (Metric.closedBall 0 1) := by
  have hzeta0 : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2)) := hasSum_zeta_two.summable
  have hzeta : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
    have h1 := (summable_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2)) 1).mpr hzeta0
    simpa [Nat.cast_add, Nat.cast_one] using h1
  let f : ℕ → ℂ → ℂ := fun N w => ∑ n ∈ Finset.range N, w ^ (n + 1) / ((n + 1 : ℂ) ^ 2)
  have hu : TendstoUniformlyOn f Li2 atTop (Metric.closedBall 0 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have htend : Tendsto (fun N : ℕ => ∑' n : ℕ, (1 : ℝ) / (((n + N : ℕ) : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
      have hsub : Tendsto (fun N : ℕ => (∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 2) -
          ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1) ^ 2) atTop
          (𝓝 ((∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 2) - ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 2)) :=
        tendsto_const_nhds.sub hzeta.hasSum.tendsto_sum_nat
      rw [sub_self] at hsub
      refine hsub.congr (fun N => ?_)
      have hs := hzeta.sum_add_tsum_nat_add N
      linarith
    filter_upwards [htend.eventually (gt_mem_nhds hε)] with N hN w hw
    have hw1 : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    have hsw := summable_Li2_closedBall hw1
    have htail : Li2 w - f N w = ∑' n : ℕ, w ^ (n + N + 1) / ((((n + N : ℕ) : ℂ) + 1) ^ 2) := by
      have hs := hsw.sum_add_tsum_nat_add N
      dsimp [Li2, f]
      have h1 : (∑' n : ℕ, w ^ (n + N + 1) / ((((n + N : ℕ) : ℂ) + 1) ^ 2)) =
          ∑' n : ℕ, w ^ ((n + N) + 1) / ((((n + N : ℕ) : ℂ) + 1) ^ 2) := by
        refine tsum_congr (fun n => ?_); rfl
      rw [h1]
      exact sub_eq_of_eq_add' hs.symm
    have hs_tail : Summable (fun n : ℕ => ‖w ^ (n + N + 1) / ((((n + N : ℕ) : ℂ) + 1) ^ 2)‖) := by
      have hs0 := (hsw.comp_injective (add_left_injective N)).norm
      refine hs0.congr (fun n => ?_); simp [Nat.cast_add]
    rw [dist_eq_norm, htail]
    calc ‖∑' n : ℕ, w ^ (n + N + 1) / ((((n + N : ℕ) : ℂ) + 1) ^ 2)‖
        ≤ ∑' n : ℕ, ‖w ^ (n + N + 1) / ((((n + N : ℕ) : ℂ) + 1) ^ 2)‖ :=
          norm_tsum_le_tsum_norm hs_tail
      _ ≤ ∑' n : ℕ, (1 : ℝ) / (((n + N : ℕ) : ℝ) + 1) ^ 2 := by
          refine Summable.tsum_le_tsum (fun n => ?_) hs_tail ?_
          · rw [norm_div, norm_pow, norm_pow]
            have hden : ‖(((n + N : ℕ) : ℂ) + 1)‖ ^ 2 = (((n + N : ℕ) : ℝ) + 1) ^ 2 := by
              rw [show (((n + N : ℕ) : ℂ) + 1) = (((n + N + 1 : ℕ) : ℂ)) by push_cast; rfl,
                Complex.norm_natCast]
              push_cast; rfl
            rw [hden]
            gcongr
            exact pow_le_one₀ (norm_nonneg w) hw1
          · exact (hzeta.comp_injective (add_left_injective N)).congr (fun n => by simp [Nat.cast_add])
      _ < ε := hN
  refine hu.continuousOn ((Filter.Eventually.of_forall (fun N => ?_)).frequently)
  dsimp [f]
  fun_prop

theorem hasSum_zeta_two_shift :
    HasSum (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
  have h1 : HasSum (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 2)) (Real.pi ^ 2 / 6) :=
    (hasSum_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2)) 1).mpr (by simpa using hasSum_zeta_two)
  refine h1.congr_fun (fun n => ?_)
  simp [Nat.cast_add]

theorem hasSum_even_inv_sq :
    HasSum (fun k : ℕ => (1 : ℝ) / (2 * (k : ℝ) + 2) ^ 2) (Real.pi ^ 2 / 24) := by
  have h : (fun k : ℕ => (1 : ℝ) / (2 * (k : ℝ) + 2) ^ 2) =
      fun k : ℕ => (1 / 4 : ℝ) * ((1 : ℝ) / ((k : ℝ) + 1) ^ 2) :=
    funext fun k => by field_simp; ring
  rw [h, show Real.pi ^ 2 / 24 = (1 / 4 : ℝ) * (Real.pi ^ 2 / 6) by ring]
  exact hasSum_zeta_two_shift.mul_left _

theorem hasSum_odd_inv_sq :
    HasSum (fun k : ℕ => (1 : ℝ) / (2 * (k : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 8) := by
  have hs_odd : Summable (fun k : ℕ => (1 : ℝ) / (2 * (k : ℝ) + 1) ^ 2) := by
    have h0 := hasSum_zeta_two_shift.summable.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
    exact h0.congr (fun k => by simp)
  have he : HasSum (fun k : ℕ => (1 : ℝ) / ((((2 * k : ℕ) : ℝ) + 1) ^ 2))
      (∑' k : ℕ, (1 : ℝ) / (2 * (k : ℝ) + 1) ^ 2) :=
    hs_odd.hasSum.congr_fun (fun k => by push_cast; rfl)
  have ho : HasSum (fun k : ℕ => (1 : ℝ) / ((((2 * k + 1 : ℕ) : ℝ) + 1) ^ 2)) (Real.pi ^ 2 / 24) :=
    hasSum_even_inv_sq.congr_fun (fun k => by push_cast; ring)
  have hsplit := HasSum.even_add_odd (f := fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2) he ho
  have hval : ∑' k : ℕ, (1 : ℝ) / (2 * (k : ℝ) + 1) ^ 2 = Real.pi ^ 2 / 8 := by
    have huniq := hasSum_zeta_two_shift.unique hsplit
    linarith
  rw [← hval]
  exact hs_odd.hasSum

theorem hasSum_eta_two :
    HasSum (fun n : ℕ => (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 12) := by
  have he : HasSum (fun k : ℕ => (-1 : ℝ) ^ (2 * k) / (((2 * k : ℕ) : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 8) := by
    refine hasSum_odd_inv_sq.congr_fun (fun k => ?_)
    rw [pow_mul, neg_one_sq, one_pow]; push_cast; rfl
  have ho : HasSum (fun k : ℕ => (-1 : ℝ) ^ (2 * k + 1) / (((2 * k + 1 : ℕ) : ℝ) + 1) ^ 2) (-(Real.pi ^ 2 / 24)) := by
    refine hasSum_even_inv_sq.neg.congr_fun (fun k => ?_)
    rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, neg_div]; push_cast; ring
  have h := HasSum.even_add_odd (f := fun n : ℕ => (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 2) he ho
  rwa [show Real.pi ^ 2 / 8 + -(Real.pi ^ 2 / 24) = Real.pi ^ 2 / 12 by ring] at h

theorem Li2_neg_one :
    Li2 (-1) = -((Real.pi ^ 2 / 12 : ℝ) : ℂ) := by
  have hr : HasSum (fun n : ℕ => -((-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 2)) (-(Real.pi ^ 2 / 12)) :=
    hasSum_eta_two.neg
  have hc : HasSum (fun n : ℕ => ((-((-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 2) : ℝ) : ℂ))
      (((-(Real.pi ^ 2 / 12) : ℝ) : ℂ)) :=
    hr.map Complex.ofRealHom Complex.continuous_ofReal
  have h1 : HasSum (fun n : ℕ => (-1 : ℂ) ^ (n + 1) / ((n + 1 : ℂ) ^ 2))
      (-((Real.pi ^ 2 / 12 : ℝ) : ℂ)) := by
    rw [Complex.ofReal_neg] at hc
    refine hc.congr_fun (fun n => ?_)
    push_cast
    rw [pow_succ']
    ring
  exact h1.tsum_eq

theorem summable_catalan :
    Summable (fun n : ℕ => (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) ^ 2) := by
  refine .of_norm_bounded hasSum_odd_inv_sq.summable (fun n => ?_)
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg (sq_nonneg _)]

theorem Li2_I :
    Li2 I = -((Real.pi ^ 2 / 48 : ℝ) : ℂ) + I * (catalanConstant : ℂ) := by
  have hcat : HasSum (fun k : ℕ => ((((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ 2 : ℝ) : ℂ)))
      (catalanConstant : ℂ) :=
    summable_catalan.hasSum.map Complex.ofRealHom Complex.continuous_ofReal
  have heven : HasSum (fun k : ℕ => I ^ (2 * k + 1) / (((2 * k : ℕ) : ℂ) + 1) ^ 2)
      (I * (catalanConstant : ℂ)) := by
    have hm : HasSum (fun k : ℕ => I * ((((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ 2 : ℝ) : ℂ)))
        (I * (catalanConstant : ℂ)) := hcat.mul_left I
    refine hm.congr_fun (fun k => ?_)
    push_cast
    rw [pow_succ', pow_mul, I_sq]
    ring
  have heta : HasSum (fun k : ℕ => ((((-1 : ℝ) ^ k / ((k : ℝ) + 1) ^ 2 : ℝ) : ℂ)))
      ((Real.pi ^ 2 / 12 : ℝ) : ℂ) :=
    hasSum_eta_two.map Complex.ofRealHom Complex.continuous_ofReal
  have hodd : HasSum (fun k : ℕ => I ^ ((2 * k + 1) + 1) / (((2 * k + 1 : ℕ) : ℂ) + 1) ^ 2)
      (-((Real.pi ^ 2 / 48 : ℝ) : ℂ)) := by
    have hm : HasSum (fun k : ℕ => (-1 / 4 : ℂ) * ((((-1 : ℝ) ^ k / ((k : ℝ) + 1) ^ 2 : ℝ) : ℂ)))
        ((-1 / 4 : ℂ) * ((Real.pi ^ 2 / 12 : ℝ) : ℂ)) := heta.mul_left (-1 / 4 : ℂ)
    have hval : (-1 / 4 : ℂ) * ((Real.pi ^ 2 / 12 : ℝ) : ℂ) = -((Real.pi ^ 2 / 48 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hval] at hm
    refine hm.congr_fun (fun k => ?_)
    have h4 : (((2 * k + 1 : ℕ) : ℂ) + 1) ^ 2 = 4 * ((k : ℂ) + 1) ^ 2 := by push_cast; ring
    have h4r : (((k : ℕ) : ℂ) + 1) ^ 2 ≠ 0 := by
      have : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      exact pow_ne_zero 2 this
    rw [h4, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul, I_sq, pow_succ']
    push_cast
    field_simp [h4r]
  have htot := HasSum.even_add_odd (f := fun n : ℕ => I ^ (n + 1) / ((n + 1 : ℂ) ^ 2)) heven hodd
  rw [add_comm] at htot
  exact htot.tsum_eq

theorem integral_w0_w1 :
    iteratedIntegral (.mk gammaDom) [poleForm pℂ false, poleForm pℂ true] =
      -((Real.pi ^ 2 / 16 : ℝ) : ℂ) + (I * Real.pi / 2) * (Real.log 2 : ℂ) -
        I * (catalanConstant : ℂ) := by
  let toI : ℝ → unitInterval := fun t => ⟨max 0 (min 1 t), le_max_left _ _,
    max_le zero_le_one (min_le_left _ _)⟩
  have htoI_cont : Continuous toI := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_const.max (continuous_const.min continuous_id)
  have htoI_val {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : (toI t : ℝ) = t := by
    simp [toI, min_eq_right ht1, max_eq_right ht0]
  let c : ℝ → poleDomain pℂ := fun t => gammaDom (toI t)
  let γ : ∀ t : ℝ, πpath (gammaDom 0) (c t) := fun t => .mk (gammaDom.subpath 0 (toI t))
  have hbranch (t : ℝ) : BranchAt c γ t :=
    (branchAt_subpath gammaDom 0 (toI t)).comp htoI_cont.continuousAt
  let pStrip : ℂ → poleDomain pℂ := fun w =>
    if h : |w.im| < 1 / 4 then straightDom w h else ptNegOne
  have hpStrip_val {w : ℂ} (hw : |w.im| < 1 / 4) : (pStrip w : ℂ) = straightMap w := by
    dsimp [pStrip]; rw [dite_eq_left hw]; rfl
  have hpStrip (t : ℝ) : HolAt pStrip (t : ℂ) := by
    let S : Set ℂ := {w : ℂ | |w.im| < 1 / 4}
    have hS_open : IsOpen S := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
    have htS : (t : ℂ) ∈ S := by simp [S]
    have hdiff : DifferentiableOn ℂ (fun w : ℂ => (pStrip w : ℂ)) S := by
      intro w hw
      have heq : (fun z : ℂ => (pStrip z : ℂ)) =ᶠ[𝓝 w] straightMap := by
        filter_upwards [hS_open.mem_nhds hw] with z hz
        exact hpStrip_val hz
      refine (DifferentiableAt.congr_of_eventuallyEq ?_ heq).differentiableWithinAt
      unfold straightMap; fun_prop
    exact regAt_subtype.mpr (holAt_iff.mpr (hdiff.analyticOnNhd hS_open (t : ℂ) htS))
  let F : ℝ → ℂ := fun t => iteratedIntegral (γ t) [poleForm pℂ false, poleForm pℂ true]
  let l0 : ℝ → ℂ := fun t => Complex.log (-straightMap (t : ℂ))
  let G : ℝ → ℂ := fun t => -Li2 (straightMap (t : ℂ)) - (Real.log 2 : ℂ) * l0 t
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun t =>
    iteratedIntegral_continuousAt (hbranch t) _
  have hslit_neg (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : -straightMap (t : ℂ) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_cases h1 : t = 1
    · right; subst h1; unfold straightMap; simp
    · left
      have hlt : t < 1 := lt_of_le_of_ne ht.2 h1
      have hre : (-straightMap (t : ℂ)).re = 1 - t := by unfold straightMap; simp; ring
      rw [hre]; linarith
  have hG_cont : ContinuousOn G (Set.Icc 0 1) := by
    refine ContinuousOn.sub ?_ (ContinuousOn.mul continuousOn_const ?_)
    · refine ContinuousOn.neg (Li2_continuousOn_closedBall.comp ?_ (fun t ht => ?_))
      · unfold straightMap; fun_prop
      · rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) zero_le_one]
        rw [one_pow, ← Complex.normSq_eq_norm_sq]
        have hnsq : Complex.normSq (straightMap (t : ℂ)) = (t - 1) ^ 2 + t ^ 2 := by
          unfold straightMap
          simp [Complex.normSq_apply]; ring
        rw [hnsq]
        nlinarith [ht.1, ht.2]
    · intro t ht
      have hc : ContinuousAt (fun s : ℝ => -straightMap (s : ℂ)) t := by unfold straightMap; fun_prop
      exact (ContinuousAt.clog hc (hslit_neg t ht)).continuousWithinAt
  have hderiv (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) : HasDerivAt (fun s => F s - G s) 0 t := by
    have heq : c =ᶠ[𝓝 t] pStrip ∘ ((↑) : ℝ → ℂ) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      have hto : toI s = ⟨s, hs.1.le, hs.2.le⟩ := Subtype.ext (htoI_val hs.1.le hs.2.le)
      have hsim : |(s : ℂ).im| < 1 / 4 := by simp
      ext
      simp only [c, Function.comp_apply, gammaDom, Path.coe_mk_mk, hto, straightDom]
      exact (hpStrip_val hsim).symm
    have dF := (iteratedIntegral_deriv_cons (γ t) (poleForm pℂ false) [poleForm pℂ true]).branch_real
      (hbranch t) (hpStrip t) Complex.ofRealCLM.hasDerivAt heq
    have hnorm_lt : ‖straightMap (t : ℂ)‖ < 1 := by
      rw [← sq_lt_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← Complex.normSq_eq_norm_sq]
      have hnsq : Complex.normSq (straightMap (t : ℂ)) = (t - 1) ^ 2 + t ^ 2 := by
        unfold straightMap
        simp [Complex.normSq_apply]; ring
      rw [hnsq]
      nlinarith [ht.1, ht.2]
    have hne0 : straightMap (t : ℂ) ≠ 0 := by
      intro h
      have him := congrArg Complex.im h
      unfold straightMap at him; simp at him; linarith [ht.1]
    have hw1_sub : iteratedIntegral (γ t) [poleForm pℂ true] =
        Complex.log (1 - straightMap (t : ℂ)) - (Real.log 2 : ℂ) := by
      let p_t : Path (gammaDom 0) (c t) := gammaDom.subpath 0 (toI t)
      have hsub_val (u : unitInterval) : ((p_t u : poleDomain pℂ) : ℂ) =
          straightMap (((u : ℝ) * t : ℝ) : ℂ) := by
        have hto : toI t = ⟨t, ht.1.le, ht.2.le⟩ := Subtype.ext (htoI_val ht.1.le ht.2.le)
        have hcc : ((Set.Icc.convexComb (0 : unitInterval) (toI t) u : unitInterval) : ℝ) = (u : ℝ) * t := by
          simp [Set.Icc.convexComb, hto]
        change (gammaDom (Set.Icc.convexComb (0 : unitInterval) (toI t) u) : ℂ) = _
        have hg : (gammaDom (Set.Icc.convexComb (0 : unitInterval) (toI t) u) : ℂ) =
            straightMap ((Set.Icc.convexComb (0 : unitInterval) (toI t) u : unitInterval) : ℝ) := rfl
        rw [hg, hcc]
      let ls : unitInterval → ℂ := fun u => Complex.log (1 - straightMap (((u : ℝ) * t : ℝ) : ℂ))
      have hslit1 (u : unitInterval) : 1 - straightMap (((u : ℝ) * t : ℝ) : ℂ) ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff]; left
        have hre : (1 - straightMap (((u : ℝ) * t : ℝ) : ℂ)).re = 2 - (u : ℝ) * t := by
          unfold straightMap; simp; ring
        rw [hre]
        nlinarith [u.2.1, u.2.2, ht.1, ht.2]
      have hls_cont : Continuous ls := by
        refine Continuous.clog ?_ hslit1
        unfold straightMap; fun_prop
      have hls_exp (u : unitInterval) :
          Complex.exp (ls u - ls 0) = ((p_t u : ℂ) - pℂ true) / ((p_t 0 : ℂ) - pℂ true) := by
        have hz := Complex.slitPlane_ne_zero (hslit1 u)
        have hz0 := Complex.slitPlane_ne_zero (hslit1 0)
        rw [Complex.exp_sub, Complex.exp_log hz, Complex.exp_log hz0, hsub_val u, hsub_val 0]
        simp only [Set.Icc.coe_zero, zero_mul, Complex.ofReal_zero, pℂ_true]
        have hs0_eq : straightMap 0 = (-1 : ℂ) := by unfold straightMap; ring
        rw [hs0_eq]
        push_cast; ring
      have hres := single_pole_log pℂ true p_t ls hls_cont hls_exp
      rw [show (γ t : πpath (gammaDom 0) (c t)) = .mk p_t from rfl, hres]
      have hl1 : ls 1 = Complex.log (1 - straightMap (t : ℂ)) := by simp [ls]
      have hs0 : 1 - straightMap 0 = (2 : ℂ) := by unfold straightMap; ring
      have hlog2 : Complex.log (2 : ℂ) = (Real.log 2 : ℂ) := by
        rw [← Complex.ofReal_ofNat, Complex.ofReal_log (by norm_num)]
      have hl0 : ls 0 = (Real.log 2 : ℂ) := by
        simp only [ls, Set.Icc.coe_zero, zero_mul, Complex.ofReal_zero, hs0, hlog2]
      rw [hl1, hl0]
    have hsmap : HasDerivAt straightMap (1 + I) (t : ℂ) := by
      unfold straightMap
      have h1 : HasDerivAt (fun w : ℂ => -1 + w * (1 + I)) (1 * (1 + I)) (t : ℂ) :=
        ((hasDerivAt_id (t : ℂ)).mul_const (1 + I)).const_add (-1 : ℂ)
      simpa using h1
    have dLi2 : HasDerivAt (fun s : ℝ => -Li2 (straightMap (s : ℂ)))
        (-((-Complex.log (1 - straightMap (t : ℂ)) / straightMap (t : ℂ)) * (1 + I))) t :=
      ((hasDerivAt_Li2 hnorm_lt hne0).comp (t : ℂ) hsmap).comp_ofReal.neg
    have dl0 : HasDerivAt (fun s : ℝ => (Real.log 2 : ℂ) * l0 s)
        ((Real.log 2 : ℂ) * ((-straightMap (t : ℂ))⁻¹ * -(1 + I))) t := by
      have hsneg : HasDerivAt (fun w : ℂ => -straightMap w) (-(1 + I)) (t : ℂ) := hsmap.neg
      have hdlog := ((Complex.hasDerivAt_log (hslit_neg t ⟨ht.1.le, ht.2.le⟩)).comp (t : ℂ) hsneg).comp_ofReal
      exact hdlog.const_mul (Real.log 2 : ℂ)
    have dG := dLi2.sub dl0
    have hmatch : (poleForm pℂ false).eval pStrip (t : ℂ) * iteratedIntegral (γ t) [poleForm pℂ true] *
        (Complex.ofRealCLM 1) -
        (-((-Complex.log (1 - straightMap (t : ℂ)) / straightMap (t : ℂ)) * (1 + I)) -
          (Real.log 2 : ℂ) * ((-straightMap (t : ℂ))⁻¹ * -(1 + I))) = 0 := by
      rw [poleForm_eval pℂ false (hpStrip t)]
      have hderiv_pStrip : deriv (fun w : ℂ => (pStrip w : ℂ)) (t : ℂ) = 1 + I := by
        have heq_w : (fun w : ℂ => (pStrip w : ℂ)) =ᶠ[𝓝 (t : ℂ)] straightMap := by
          have hopen : IsOpen {w : ℂ | |w.im| < 1 / 4} :=
            isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
          filter_upwards [hopen.mem_nhds (by simp : |(t : ℂ).im| < 1 / 4)] with w hw
          exact hpStrip_val hw
        rw [heq_w.deriv_eq]
        exact hsmap.deriv
      have hp_val : (pStrip (t : ℂ) : ℂ) = straightMap (t : ℂ) := hpStrip_val (by simp)
      rw [hderiv_pStrip, hp_val, pℂ_false, sub_zero, hw1_sub]
      simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one]
      field_simp [hne0]
      ring
    have hsub := dF.sub dG
    rw [hmatch] at hsub
    exact hsub
  have H_const_Ioo : ∀ s ∈ Set.Ioo (0 : ℝ) 1, F s - G s = F (1 / 2) - G (1 / 2) := by
    have hdiff_Ioo : DifferentiableOn ℝ (fun s => F s - G s) (Set.Ioo 0 1) := fun s hs =>
      (hderiv s hs).differentiableAt.differentiableWithinAt
    have hfderiv_zero : ∀ s ∈ Set.Ioo (0 : ℝ) 1, fderivWithin ℝ (fun s => F s - G s) (Set.Ioo 0 1) s = 0 := by
      intro s hs
      have hfd := (hderiv s hs).hasFDerivAt.hasFDerivWithinAt (s := Set.Ioo (0 : ℝ) 1)
      rw [hfd.fderivWithin (isOpen_Ioo.uniqueDiffWithinAt hs)]
      ext; simp
    intro s hs
    exact (convex_Ioo (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero hdiff_Ioo hfderiv_zero
      hs (by norm_num)
  have hH_cont : ContinuousOn (fun s => F s - G s) (Set.Icc 0 1) :=
    hF_cont.continuousOn.sub hG_cont
  have h0_eq : F 0 - G 0 = F (1 / 2) - G (1 / 2) := by
    let u : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
    have hu_mem (n : ℕ) : u n ∈ Set.Ioo (0 : ℝ) 1 := by
      dsimp [u]
      constructor
      · positivity
      · rw [div_lt_one (by positivity)]; linarith
    have hu_icc (n : ℕ) : u n ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self (hu_mem n)
    have htend_u : Tendsto u atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have htend_H : Tendsto (fun n => F (u n) - G (u n)) atTop (𝓝 (F 0 - G 0)) :=
      (hH_cont 0 (Set.left_mem_Icc.mpr zero_le_one)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u htend_u
          (Filter.Eventually.of_forall hu_icc))
    have htend_c : Tendsto (fun n => F (u n) - G (u n)) atTop (𝓝 (F (1 / 2) - G (1 / 2))) :=
      tendsto_const_nhds.congr (fun n => (H_const_Ioo (u n) (hu_mem n)).symm)
    exact tendsto_nhds_unique htend_H htend_c
  have h1_eq : F 1 - G 1 = F (1 / 2) - G (1 / 2) := by
    let v : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
    have hv_mem (n : ℕ) : v n ∈ Set.Ioo (0 : ℝ) 1 := by
      dsimp [v]
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      have hlt : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
      constructor <;> linarith
    have hv_icc (n : ℕ) : v n ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self (hv_mem n)
    have htend_v : Tendsto v atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    have htend_H : Tendsto (fun n => F (v n) - G (v n)) atTop (𝓝 (F 1 - G 1)) :=
      (hH_cont 1 (Set.right_mem_Icc.mpr zero_le_one)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within v htend_v
          (Filter.Eventually.of_forall hv_icc))
    have htend_c : Tendsto (fun n => F (v n) - G (v n)) atTop (𝓝 (F (1 / 2) - G (1 / 2))) :=
      tendsto_const_nhds.congr (fun n => (H_const_Ioo (v n) (hv_mem n)).symm)
    exact tendsto_nhds_unique htend_H htend_c
  have h10 : F 1 - G 1 = F 0 - G 0 := h1_eq.trans h0_eq.symm
  have hF0 : F 0 = 0 := by
    have hto0 : toI 0 = 0 := Subtype.ext (htoI_val le_rfl zero_le_one)
    have hc0 : gammaDom (toI 0) = gammaDom 0 := by simp [hto0]
    have hp0 : gammaDom.subpath 0 (toI 0) = (Path.refl (gammaDom 0)).cast rfl hc0 := by
      ext u; simp [Path.subpath, hto0]
    dsimp [F, γ]
    rw [hp0, show Path.Homotopic.Quotient.mk ((Path.refl (gammaDom 0)).cast rfl hc0) =
        (Path.Homotopic.Quotient.refl (gammaDom 0)).cast rfl hc0 from rfl,
      iteratedIntegral_cast, iteratedIntegral_refl_cons]
  have hF1 : F 1 = iteratedIntegral (.mk gammaDom) [poleForm pℂ false, poleForm pℂ true] := by
    have hto1 : toI 1 = 1 := Subtype.ext (htoI_val zero_le_one le_rfl)
    have hc1 : gammaDom (toI 1) = ptI := by simp [hto1, gammaDom.target]
    have hp1 : gammaDom.subpath 0 (toI 1) = gammaDom.cast gammaDom.source hc1 := by
      ext u; simp [Path.subpath, hto1]
    dsimp [F, γ]
    rw [hp1, show Path.Homotopic.Quotient.mk (gammaDom.cast gammaDom.source hc1) =
        (Path.Homotopic.Quotient.mk gammaDom).cast gammaDom.source hc1 from rfl,
      iteratedIntegral_cast]
  have hG1 : G 1 = ((Real.pi ^ 2 / 48 : ℝ) : ℂ) - I * (catalanConstant : ℂ) +
      (I * Real.pi / 2) * (Real.log 2 : ℂ) := by
    dsimp [G, l0]
    have hs1 : straightMap (1 : ℂ) = I := by unfold straightMap; ring
    rw [hs1, Li2_I, Complex.log_neg_I]
    push_cast; ring
  have hG0 : G 0 = ((Real.pi ^ 2 / 12 : ℝ) : ℂ) := by
    dsimp [G, l0]
    have hs0 : straightMap (0 : ℂ) = -1 := by unfold straightMap; ring
    rw [hs0, Li2_neg_one, neg_neg, neg_neg, Complex.log_one, mul_zero, sub_zero]
  rw [← hF1]
  calc F 1 = F 0 + (G 1 - G 0) := by linear_combination h10
    _ = -((Real.pi ^ 2 / 16 : ℝ) : ℂ) + (I * Real.pi / 2) * (Real.log 2 : ℂ) -
          I * (catalanConstant : ℂ) := by
        rw [hF0, hG1, hG0]; push_cast; ring

end OAI.NumberTheory.Transcendence.Catalan
