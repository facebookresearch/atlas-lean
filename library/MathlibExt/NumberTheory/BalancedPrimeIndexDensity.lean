/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeCounting.DirichletDensityArithmeticProgression
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

namespace MetaMathlibExt
noncomputable section
open Filter Finset Topology
private def cut (a : ℝ) (k : ℕ) := ⌊a*k⌋₊
private noncomputable def pick (a : ℝ) (k : ℕ) : ℝ := if cut a k < cut a (k+1) then 1 else 0
/-- Select a prime when the floor increases at its index in the increasing list of primes. -/
public def balancedPrimes (a : ℝ) : Set ℕ :=
  {p | p.Prime ∧ cut a (Nat.count Nat.Prime p)<cut a (Nat.count Nat.Prime p+1)}
private lemma step (a : ℝ) (ha : 0 < a) (hb : a < 1) (n : ℕ) :
    cut a (n+1)=cut a n+(if cut a n<cut a (n+1) then 1 else 0) := by
  have lo : cut a n≤cut a (n+1) := by apply Nat.floor_mono; push_cast; nlinarith
  have hi : cut a (n+1)≤cut a n+1 := by
    unfold cut; rw [← Nat.floor_add_one (by positivity : 0≤a*n)]
    apply Nat.floor_mono; push_cast; nlinarith
  split_ifs <;> omega
private lemma count (a : ℝ) (ha : 0 < a) (hb : a < 1) (n : ℕ) :
    by classical exact Nat.count (· ∈ balancedPrimes a) n = cut a (Nat.count Nat.Prime n) := by
  classical
  induction n with
  | zero => simp [cut]
  | succ n ih =>
    rw [Nat.count_succ,Nat.count_succ,ih]; by_cases hp : n.Prime
    · simpa [balancedPrimes,hp] using (step a ha hb (Nat.count Nat.Prime n)).symm
    · simp [balancedPrimes,hp]
private def pvalue (k : ℕ) : ℝ := Nat.nth Nat.Prime k
private lemma pge (k : ℕ) : 2≤pvalue k := by
  unfold pvalue; exact_mod_cast (Nat.prime_nth_prime k).two_le
private def enum : ℕ ≃ Nat.Primes where
  toFun k := ⟨Nat.nth Nat.Prime k,Nat.prime_nth_prime k⟩
  invFun p := Nat.count Nat.Prime p
  left_inv k := Nat.primeCounting'_nth_eq k
  right_inv p := Subtype.ext (Nat.nth_count p.2)
private def w (s : ℝ) (k : ℕ) := pvalue k ^ (-s)
private lemma wg {s : ℝ} (hs : 1 < s) (k : ℕ) :
    0 ≤ w s k ∧ w s k ≤ (pvalue k)⁻¹ ∧ (pvalue k)⁻¹ ≤ 1 / 2 := by
  have h := pge k
  refine ⟨Real.rpow_nonneg (by linarith) _,?_,?_⟩
  · rw [← Real.rpow_neg_one]; apply Real.rpow_le_rpow_of_exponent_le <;> linarith
  · rw [one_div]; exact inv_anti₀ (by norm_num) h
private lemma summ (s : ℝ) (hs : 1 < s) : Summable (w s) := by
  have h := Real.summable_nat_rpow.mpr (show -s < -1 by linarith)
  exact h.comp_injective (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective
private lemma mainBound (a : ℝ) (ha : 0 < a) (hb : a < 1) (v : ℕ → ℝ) (pos : ∀ n, 0 ≤ v n)
    (mono : Antitone v) (su : Summable v) :
    |(∑' n, pick a n*v n)-a*(∑' n,v n)|≤v 0 := by
  let F (n : ℕ) : ℝ := (cut a n:ℝ)-a*n
  let S (n : ℕ) := ∑ k∈range n,(pick a k-a)*v k
  have ff (n) : -1≤F n ∧ F n≤0 := by
    have l := Nat.floor_le (by positivity : 0≤a*n); have u := Nat.lt_floor_add_one (a*n)
    dsimp [F,cut]; constructor <;> linarith
  have diff (n) : F (n+1)=F n+pick a n-a := by
    dsimp [F]; rw [step a ha hb n,Nat.cast_add,Nat.cast_add]; dsimp [pick]
    split_ifs <;> push_cast <;> ring
  have ind (n) : F n*v n-(v 0-v n) ≤ S n ∧ S n ≤ F n*v n := by
    induction n with
    | zero => simp [S,F,cut]
    | succ n ih =>
      change _ ≤ ∑ k∈range (n+1),_ ∧ _; simp only [S,sum_range_succ,diff] at ih ⊢
      have delta := sub_nonneg.mpr (mono (Nat.le_succ n))
      constructor
      · nlinarith [mul_nonneg (show 0≤1+F (n+1) by linarith [(ff (n+1)).1]) delta,diff n,
          congrArg (· * v n) (diff n),congrArg (· * v (n+1)) (diff n)]
      · nlinarith [mul_nonneg (neg_nonneg.mpr (ff (n+1)).2) delta,diff n,
          congrArg (· * v n) (diff n),congrArg (· * v (n+1)) (diff n)]
  have chosen : Summable (fun n ↦ pick a n*v n) := su.of_nonneg_of_le
    (fun n ↦ by dsimp [pick]; split_ifs <;> simp [pos])
    (fun n ↦ by dsimp [pick]; split_ifs <;> simp [pos])
  have sums := (chosen.sub (su.mul_left a)).hasSum.tendsto_sum_nat
  rw [chosen.tsum_sub (su.mul_left a),tsum_mul_left] at sums
  apply le_of_tendsto sums.abs; filter_upwards with n
  simp_rw [← sub_mul]; change |S n|≤_; rw [abs_le]; have h := ind n
  constructor <;> nlinarith [mul_nonneg (show 0≤1+F n by linarith [(ff n).1]) (pos n),
    mul_nonneg (neg_nonneg.mpr (ff n).2) (pos n)]
private def H (s : ℝ) := Real.log (1/(s-1))
private lemma grow : Tendsto H (𝓝[>] 1) atTop := by
  have h : Tendsto (fun s : ℝ ↦ s-1) (𝓝[>] 1) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr; constructor
    · simpa using (tendsto_id.sub_const (1:ℝ)).mono_left (nhdsWithin_le_nhds : 𝓝[>] (1:ℝ)≤𝓝 1)
    · filter_upwards [self_mem_nhdsWithin] with s hs; exact sub_pos.mpr hs
  apply (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h)).congr
  intro x; simp [H,one_div,Real.log_inv]
private lemma boundedRatio {f : ℝ → ℝ} (a C : ℝ)
    (hc : ∀ᶠ s in 𝓝[>] 1, |f s - a * H s| ≤ C) :
    Tendsto (fun s ↦ f s / H s) (𝓝[>] 1) (𝓝 a) := by
  have z := (tendsto_const_nhds (x := C)).div_atTop grow
  have pos := grow.eventually_gt_atTop 0
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ ↦ norm_nonneg _)) _ z
  filter_upwards [hc,pos] with s hs h
  rw [Real.norm_eq_abs,show f s / H s - a = (f s - a * H s) / H s by field_simp,
    abs_div,abs_of_pos h]; gcongr
private def mass (a s : ℝ) := ∑' k, pick a k*w s k
private def logMass (a s : ℝ) := ∑' k, pick a k*(-Real.log (1-w s k))
private lemma masses (a : ℝ) (ha : 0 < a) (hb : a < 1) : ∃ C : ℝ, ∀ᶠ s in 𝓝[>] 1,
    |mass a s-a*H s|≤C ∧ |logMass a s-a*H s|≤C := by
  obtain ⟨D,_,hD⟩ := NumberTheory.PrimeCounting.prime_sums_near_one.1.exists_pos
  let err := ∑' k, 2*(pvalue k)^(-2:ℝ)
  have es : Summable (fun k ↦ 2*(pvalue k)^(-2:ℝ)) := (summ 2 (by norm_num)).mul_left _
  refine ⟨1+|a| * D+err,?_⟩
  filter_upwards [hD.bound,self_mem_nhdsWithin] with s hs h1
  change 1<s at h1
  have bd := mainBound a ha hb (w s) (fun k ↦ (wg h1 k).1) (fun k l h ↦
    Real.rpow_le_rpow_of_nonpos (by linarith [pge k]) (by
      unfold pvalue; exact_mod_cast (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone h)
      (by linarith : -s≤0)) (summ s h1)
  have all : (∑' p : Nat.Primes,(p.val:ℝ)^(-s))=∑' k,w s k := (enum.tsum_eq _).symm
  change ‖(∑' p : Nat.Primes,(p.val:ℝ)^(-s))-H s‖≤D*‖(1:ℝ)‖ at hs
  rw [all,Real.norm_eq_abs,norm_one,mul_one] at hs
  have wc := wg h1 0
  have first : |mass a s-a*H s|≤1+|a| * D := by
    calc _ ≤ |(∑' k,pick a k*w s k)-a*(∑' k,w s k)|+|a| * |(∑' k,w s k)-H s| := by
               rw [← abs_mul]; apply le_trans (le_of_eq ?_) (abs_add_le _ _); dsimp [mass]; ring_nf
         _ ≤ _ := add_le_add (bd.trans (by linarith)) (mul_le_mul_of_nonneg_left hs (abs_nonneg a))
  let e (k) := pick a k*(-Real.log (1-w s k)-w s k)
  have est (k) : 0≤e k ∧ e k≤2*(pvalue k)^(-2:ℝ) := by
    have ⟨p,q,r⟩ := wg h1 k; have hp : 0<1-w s k := by linarith
    have low := Real.log_le_sub_one_of_pos hp
    have up := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [Real.log_inv] at up
    have h := (le_div_iff₀ hp).mp (show -Real.log (1-w s k)+1≤1/(1-w s k) by
      simpa [one_div] using (by linarith : -Real.log (1-w s k)+1≤(1-w s k)⁻¹))
    have bound : -Real.log (1-w s k)-w s k≤2*(w s k)^2 := by
      nlinarith [mul_nonneg (sq_nonneg (w s k)) (show 0≤1-2*w s k by linarith),
        mul_nonneg (show 0≤-Real.log (1-w s k)-w s k by linarith)
          (show 0≤1/2-w s k by linarith)]
    have ww : (w s k)^2≤(pvalue k)^(-2:ℝ) := by
      rw [Real.rpow_neg (by linarith [pge k]),Real.rpow_two,← inv_pow]; gcongr
    dsimp [e,pick]; split_ifs <;> simp only [one_mul,zero_mul] <;> constructor <;>
      nlinarith [Real.rpow_nonneg (by linarith [pge k]) (-2:ℝ)]
  have se := es.of_nonneg_of_le (fun k ↦ (est k).1) (fun k ↦ (est k).2)
  have chosen : Summable (fun k ↦ pick a k*w s k) := (summ s h1).of_nonneg_of_le
    (fun k ↦ by dsimp [pick]; split_ifs <;> simp [(wg h1 k).1])
    (fun k ↦ by dsimp [pick]; split_ifs <;> simp [(wg h1 k).1])
  have sumE : logMass a s=mass a s+∑' k,e k := by
    rw [logMass,mass,← chosen.tsum_add se]; apply tsum_congr; intro k; dsimp [e]; ring
  have e0 : 0≤∑' k,e k := tsum_nonneg (fun k ↦ (est k).1)
  have emax := se.tsum_le_tsum (fun k ↦ (est k).2) es
  have ep : 0≤err := e0.trans emax; constructor
  · linarith
  · rw [sumE,abs_le]; rw [abs_le] at first; constructor <;> linarith

private lemma hit (a : ℝ) (j : ℕ) : (enum j : ℕ) ∈ balancedPrimes a ↔ cut a j<cut a (j+1) := by
  have prime : (enum j).val.Prime := (enum j).property
  have id : Nat.count Nat.Prime (enum j).val = j := enum.left_inv j
  exact (and_iff_right prime).trans (by rw [id])

/-- The partial Euler product on the real axis, over the selected primes. -/
public def balancedPrimeEuler (a s : ℝ) : ℝ := by
  classical exact ∏' p : Nat.Primes, if p.val∈balancedPrimes a then (1-(p.val:ℝ)^(-s))⁻¹ else 1

private lemma euler (a s : ℝ) (hs : 1 < s) : balancedPrimeEuler a s = Real.exp (logMass a s) := by
  classical
  let factor (k : ℕ) := if cut a k<cut a (k+1) then (1-w s k)⁻¹ else 1
  have pos (k) : 0<1-w s k := by have ⟨_,h,q⟩ := wg hs k; linarith
  have fp (k) : 0<factor k := by dsimp [factor]; split_ifs <;> positivity [pos k]
  have fl (k) : Real.log (factor k)=pick a k*(-Real.log (1-w s k)) := by
    simp only [factor,pick]; split_ifs <;> simp
  have sl : Summable (fun k ↦ Real.log (1-w s k)) := by
    simpa only [sub_eq_add_neg] using Real.summable_log_one_add_of_summable (summ s hs).neg
  have nonneg (k : ℕ) : 0 ≤ -Real.log (1-w s k) :=
    neg_nonneg.mpr (Real.log_nonpos (pos k).le (by linarith [(wg hs k).1]))
  have cover : Summable (fun k ↦ Real.log (factor k)) := sl.neg.of_nonneg_of_le
    (fun k ↦ by rw [fl]; dsimp [pick]; split_ifs <;> simp [nonneg k])
    (fun k ↦ by rw [fl]; dsimp [pick]; split_ifs <;> simp [nonneg k])
  rw [balancedPrimeEuler,← enum.tprod_eq]
  change (∏' j, if (enum j).val∈balancedPrimes a then (1-w s j)⁻¹ else 1)=_
  simp_rw [hit]; change (∏' j,factor j)=_
  rw [← Real.rexp_tsum_eq_tprod fp cover]; congr 1; exact tsum_congr fl

open scoped Classical in
private lemma asSeries (a s : ℝ) :
    (∑' p : Nat.Primes, if p.val∈balancedPrimes a then (p.val:ℝ)^(-s) else 0)=mass a s := by
  classical
  rw [← enum.tsum_eq]; apply tsum_congr; intro i
  change (if (enum i).val∈balancedPrimes a then w s i else 0)=pick a i*w s i
  rw [hit]; dsimp [pick]; split_ifs <;> simp
private lemma noPower (a : ℝ) (irr : Irrational a)
    (limit : Tendsto (fun s ↦ logMass a s / H s) (𝓝[>] 1) (𝓝 a))
    (n : ℕ) (hn : 0 < n) (F : ℂ → ℂ) (hm : MeromorphicAt F 1)
    (eq : ∀ᶠ s : ℝ in 𝓝[>] 1, F s = ((balancedPrimeEuler a s : ℝ) : ℂ) ^ n) : False := by
  have ray : Tendsto (fun s : ℝ ↦ (s:ℂ)) (𝓝[>] 1) (𝓝[≠] 1) := by
    apply tendsto_nhdsWithin_iff.mpr; refine ⟨?_,?_⟩
    · exact_mod_cast Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs; change (s:ℂ)≠1; exact_mod_cast (ne_of_gt hs)
  have order : meromorphicOrderAt F 1≠⊤ := by
    intro bad; have z := ray.eventually (meromorphicOrderAt_eq_top_iff.mp bad)
    have right : ∀ᶠ s : ℝ in 𝓝[>] 1, 1<s := self_mem_nhdsWithin
    obtain ⟨s,hs,he,hz⟩ := (right.and (eq.and z)).exists
    rw [he,euler a s hs] at hz
    exact (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))) hz
  obtain ⟨g,hg,gn,rep⟩ := (meromorphicOrderAt_ne_top_iff hm).mp order
  let m := (meromorphicOrderAt F 1).untop₀
  have gcv : Tendsto (fun s : ℝ ↦ Real.log ‖g s‖) (𝓝[>] 1) (𝓝 (Real.log ‖g 1‖)) :=
    (Real.continuousAt_log (norm_ne_zero_iff.mpr gn)).tendsto.comp
      ((hg.continuousAt.tendsto.comp (ray.mono_right nhdsWithin_le_nhds)).norm)
  have gn' : ∀ᶠ s : ℝ in 𝓝[>] 1, g s≠0 :=
    (hg.continuousAt.tendsto.comp (ray.mono_right nhdsWithin_le_nhds)).eventually_ne gn
  have rep' := ray.eventually rep
  have logEq : ∀ᶠ s : ℝ in 𝓝[>] 1,
      n * (logMass a s / H s) = -(m:ℝ) + Real.log ‖g s‖ / H s := by
    filter_upwards [eq,rep',gn',self_mem_nhdsWithin,grow.eventually_gt_atTop 0]
      with s he hr gne hs hh
    rw [he,euler a s hs] at hr
    have t := congrArg (fun z : ℂ ↦ Real.log ‖z‖) hr
    change 1<s at hs; have h0 := sub_pos.mpr hs
    change Real.log ‖((Real.exp (logMass a s):ℂ)^n)‖=Real.log ‖((s:ℂ)-1)^m *g s‖ at t
    rw [norm_pow,Real.log_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
      Real.log_exp,
      norm_mul,Real.log_mul (norm_ne_zero_iff.mpr (zpow_ne_zero _
        (sub_ne_zero.mpr (show (s:ℂ)≠1 by exact_mod_cast hs.ne')))) (norm_ne_zero_iff.mpr gne),
      norm_zpow,Real.log_zpow,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos h0] at t
    have hH : H s= -Real.log (s-1) := by simp [H,one_div,Real.log_inv]
    field_simp [hh.ne']; linear_combination t+(m:ℝ)*hH
  have lhs := (tendsto_const_nhds (x:=(n:ℝ))).mul limit
  have rhs := (tendsto_const_nhds (x:= -(m:ℝ))).add (gcv.div_atTop grow)
  have val : (n:ℝ)*a= -(m:ℝ) := by simpa using tendsto_nhds_unique (lhs.congr' logEq) rhs
  apply irr.ne_rational (-m) n; push_cast
  apply (eq_div_iff (by exact_mod_cast hn.ne')).mpr; linarith

/-- The number of selected primes up to and including a natural cutoff. -/
public def balancedPrimeCount (a : ℝ) (x : ℕ) := by
  classical exact Nat.count (·∈balancedPrimes a) (x+1)

/-- **Balanced prime sets of prescribed irrational density have no polar density.** Let $0<\alpha<1$
be irrational, let $p_k$ be the $k$th prime, and let $S$ be the set of $p_k$ with
$\lfloor k\alpha\rfloor>\lfloor(k-1)\alpha\rfloor$. Then $\#\{p\in S:p\le
x\}=\lfloor\alpha\pi(x)\rfloor$, so $S$ has natural density $\alpha$, and $\sum_{p\in
S}p^{-s}/\log\frac1{s-1}\to\alpha$ as $s\to1^+$. For no $n\ge1$ does $\prod_{p\in
S}(1-p^{-s})^{-n}$ agree, for real $s\to1^+$, with a function meromorphic at $1$; so $S$ has no
polar density.

Source: A. V. Sutherland, MIT 18.785, Fall 2016, Lecture 21, after Corollary 21.11, p. 6,
<https://math.mit.edu/classes/18.785/2016fa/LectureNotes21.pdf#page=6>, notes that natural
density need not imply polar density. The balanced prime selection and its estimates are derived. -/
public theorem balanced_prime_indices_irrational_density_not_polar (a : ℝ)
    (ha : 0 < a) (hb : a < 1) (irr : Irrational a) :
    (∀ x, balancedPrimeCount a x=⌊a*Nat.primeCounting x⌋₊) ∧
      Tendsto (fun x ↦ (balancedPrimeCount a x:ℝ)/Nat.primeCounting x) atTop (𝓝 a) ∧
      (by classical exact Tendsto (fun s : ℝ ↦ (∑' p : Nat.Primes,
        if p.val∈balancedPrimes a then (p.val:ℝ)^(-s) else 0)/Real.log (1/(s-1))) (𝓝[>] 1) (𝓝 a)) ∧
      ∀ (n : ℕ), 0<n → ¬∃ F : ℂ → ℂ, MeromorphicAt F 1 ∧
        ∀ᶠ s : ℝ in 𝓝[>] 1, F s = ((balancedPrimeEuler a s:ℝ):ℂ)^n := by
  classical
  have cnt (x : ℕ) : balancedPrimeCount a x=⌊a*Nat.primeCounting x⌋₊ := count a ha hb (x+1)
  obtain ⟨C,h⟩ := masses a ha hb
  refine ⟨cnt,?_,?_,fun n hn ⟨F,hm,he⟩ ↦
    noPower a irr (boundedRatio a C (h.mono fun _ ↦ And.right)) n hn F hm he⟩
  · have lim := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp Nat.tendsto_primeCounting
    have z := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop lim
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) _ z
    filter_upwards [lim.eventually_gt_atTop 0] with x hx
    change 0<(Nat.primeCounting x:ℝ) at hx
    rw [cnt,Real.norm_eq_abs,
      show (⌊a*Nat.primeCounting x⌋₊:ℝ)/(Nat.primeCounting x)-a=
        (⌊a*Nat.primeCounting x⌋₊-a*Nat.primeCounting x)/(Nat.primeCounting x) by
          field_simp [hx.ne'],
      abs_div,abs_of_pos hx]
    change |_ - _| / (Nat.primeCounting x:ℝ) ≤ 1 / (Nat.primeCounting x:ℝ)
    apply div_le_div_of_nonneg_right _ hx.le; rw [abs_le]; constructor <;>
      linarith [Nat.floor_le (by positivity : 0≤a*Nat.primeCounting x),
        Nat.lt_floor_add_one (a*Nat.primeCounting x)]
  · apply (boundedRatio a C (h.mono fun _ ↦ And.left)).congr
    intro s; rw [asSeries]; rfl

end
end MetaMathlibExt
