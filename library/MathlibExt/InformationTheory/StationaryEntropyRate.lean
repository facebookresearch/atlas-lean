/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.FiniteEntropy
import MathlibExt.InformationTheory.ConditionalMutualInformation
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import MathlibExt.Probability.ProbabilityMassFunction.Expectation

/-! # Strong subadditivity and stationary block entropies

All entropies are in bits. The relative-entropy inequality is summed directly over the atoms;
no truncation or finite-alphabet approximation is needed. The two endpoint-truncation laws
encode stationarity without assuming the infinite path law is atomic.

Source: Y. Polyanskiy and Y. Wu, [*Information Theory: From Coding to
Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf), prepublication
version of August 16, 2024, §6.3, Definition 6.2 and Theorem 6.3(a)–(d), pp. 109–110, for
stationary processes. Here the two limits are identified for finite one-symbol entropy. With
infinite one-symbol entropy only the normalized block limit is asserted.
-/

public section

namespace InformationTheory

open Filter Finset
open scoped ENNReal Topology

/-- **Discrete Shannon entropy.** The entropy in bits of a discrete law $p$ is the sum of
$p(x)\log_2(1/p(x))$ over its atoms. Zero masses contribute zero, and divergent entropy is
$+\infty$.

Source: Y. Polyanskiy and Y. Wu, [*Information Theory: From Coding to
Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf), prepublication
version of August 16, 2024, Definition 1.1. -/
@[expose] noncomputable def entropyBits {α : Type*} (q : PMF α) : ℝ≥0∞ :=
  ∑' x, q x * surprisal (q x)

private theorem entropy_map_as_expect {α β : Type*} (p : PMF α) (f : α → β) :
    entropyBits (p.map f) = ∑' t, p t * surprisal ((p.map f) (f t)) :=
  PMF.expectENN_map p f (fun b ↦ surprisal ((p.map f) b))

/-- Observing a function cannot increase discrete entropy. -/
private theorem entropyBits_map_le {α β : Type*} (p : PMF α) (f : α → β) :
    entropyBits (p.map f) ≤ entropyBits p := by
  rw [entropy_map_as_expect, entropyBits]
  apply tsum_le_tsum
  intro t
  by_cases h : p t = 0
  · simp [h]
  have hle := le_map_apply p f t
  have hpos := (pos_iff_ne_zero.mpr h).trans_le hle
  change p t * surprisal ((p.map f) (f t)) ≤ p t * surprisal (p t)
  rw [surprisal_of_ne_zero hpos.ne', surprisal_of_ne_zero h]
  have hlog := Real.logb_le_logb_of_le one_lt_two (ENNReal.toReal_pos h (p.apply_ne_top t))
    (ENNReal.toReal_mono ((p.map f).apply_ne_top _) hle)
  gcongr

private theorem entropy_map_equiv {α β : Type*} (p : PMF α) (e : α ≃ β) :
    entropyBits (p.map e) = entropyBits p := by
  apply le_antisymm (entropyBits_map_le p e)
  have h := entropyBits_map_le (p.map e) e.symm
  simpa only [PMF.map_comp, Equiv.symm_comp_self, PMF.map_id] using h

private noncomputable abbrev bitScale : ℝ≥0∞ := ENNReal.ofReal (1 / Real.log 2)

/-- The tangent inequality `log u ≤ u - 1` at a positive atom. Here `a` is the joint
mass, `b` the middle mass, and `c, d` the two overlapping marginal masses. -/
private theorem atom_log_bound {a b c d : ℝ≥0∞} (hab : a ≤ b) (hac : a ≤ c) (had : a ≤ d)
    (hb : b ≤ 1) (hc : c ≤ 1) (hd : d ≤ 1) :
    a * surprisal a + a * surprisal b + a * bitScale ≤
      a * surprisal c + a * surprisal d + c * d / b * bitScale := by
  by_cases ha : a = 0
  · simp [ha]
  have pos (x : ℝ≥0∞) (h : a ≤ x) := (pos_iff_ne_zero.mpr ha).trans_le h
  have fin (x : ℝ≥0∞) (h : x ≤ 1) := ne_top_of_le_ne_top ENNReal.one_ne_top h
  have rp (x : ℝ≥0∞) (hx : a ≤ x) (hx' : x ≤ 1) := ENNReal.toReal_pos (pos x hx).ne' (fin x hx')
  have nonneg (x : ℝ≥0∞) (hx : x ≤ 1) : 0 ≤ -Real.logb 2 x.toReal :=
    neg_nonneg.mpr (Real.logb_nonpos one_lt_two ENNReal.toReal_nonneg (by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top hx))
  have ha₁ := hab.trans hb
  have pa := rp a le_rfl ha₁
  have pb := rp b hab hb
  have pc := rp c hac hc
  have pd := rp d had hd
  have logpos := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
    (div_pos (mul_pos pc pd) (mul_pos pb pa))) pa.le
  rw [Real.log_div (mul_pos pc pd).ne' (mul_pos pb pa).ne', Real.log_mul pc.ne' pd.ne',
    Real.log_mul pb.ne' pa.ne'] at h
  have hcancel : a.toReal * (c.toReal * d.toReal / (b.toReal * a.toReal) - 1) =
      c.toReal * d.toReal / b.toReal - a.toReal := by field_simp
  rw [hcancel] at h
  rw [surprisal_of_ne_zero ha, surprisal_of_ne_zero (pos b hab).ne',
    surprisal_of_ne_zero (pos c hac).ne', surprisal_of_ne_zero (pos d had).ne']
  have fa := fin a ha₁
  have fref := ENNReal.div_ne_top (ENNReal.mul_ne_top (fin c hc) (fin d hd)) (pos b hab).ne'
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul,
    ENNReal.toReal_div, ENNReal.toReal_ofReal (nonneg _ ha₁), ENNReal.toReal_ofReal (nonneg _ hb),
    ENNReal.toReal_ofReal (nonneg _ hc), ENNReal.toReal_ofReal (nonneg _ hd), bitScale,
    ENNReal.toReal_ofReal (one_div_nonneg.mpr logpos.le)]
  simp only [Real.logb]
  apply (mul_le_mul_iff_of_pos_right logpos).mp
  simp only [add_mul, mul_assoc, neg_mul, div_mul_cancel₀ _ logpos.ne', mul_one]
  linarith

/-- Strong subadditivity for an arbitrary discrete law: the entropy of the triple plus the
entropy of the overlap is at most the sum of the two pair entropies. -/
private theorem entropyBits_strongSubadditivity {A B C : Type*} (q : PMF (A × B × C)) :
    entropyBits q + entropyBits (q.map fun t ↦ t.2.2) ≤
      entropyBits (q.map fun t ↦ (t.1, t.2.2)) + entropyBits (q.map fun t ↦ t.2) := by
  let L := q.map fun t ↦ (t.1, t.2.2)
  let R := q.map fun t ↦ t.2
  let M := q.map fun t ↦ t.2.2
  let ref (t : A × B × C) := L (t.1, t.2.2) * R t.2 / M t.2.2
  have hm : R.map Prod.snd = M := by simp only [R, M, PMF.map_comp]; rfl
  have hsumR (z : C) : ∑' y, R (y, z) = M z := by
    classical
    rw [← hm, PMF.map_apply, tsum_prod']
    simp only [tsum_ite_eq']
  have hbound : ∑' t, ref t ≤ 1 := by
    calc ∑' t, ref t = ∑' x, ∑' z, ∑' y, L (x, z) * R (y, z) / M z := by
           rw [tsum_prod']
           exact tsum_congr fun x ↦ tsum_prod'.trans tsum_comm
         _ ≤ ∑' x, ∑' z, L (x, z) := by
           apply tsum_le_tsum; intro x; apply tsum_le_tsum; intro z
           simp only [div_eq_mul_inv, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, hsumR]
           by_cases h : M z = 0
           · simp [h]
           · rw [mul_assoc, ENNReal.mul_inv_cancel h (M.apply_ne_top _), mul_one]
         _ = 1 := tsum_prod'.symm.trans L.tsum_coe
  have hpoint (t : A × B × C) := atom_log_bound
    (le_map_apply q (fun s ↦ s.2.2) t) (le_map_apply q (fun s ↦ (s.1, s.2.2)) t)
    (le_map_apply q (fun s ↦ s.2) t) (M.coe_le_one _) (L.coe_le_one _) (R.coe_le_one _)
  have h := tsum_le_tsum hpoint
  change (∑' t, (q t * surprisal (q t) + q t * surprisal (M t.2.2) + q t * bitScale)) ≤
    ∑' t, (q t * surprisal (L (t.1, t.2.2)) + q t * surprisal (R t.2) + ref t * bitScale) at h
  simp only [tsum_add, ENNReal.tsum_mul_right, q.tsum_coe, one_mul] at h
  apply (ENNReal.add_le_add_iff_right (a := bitScale) ENNReal.ofReal_ne_top).mp
  rw [entropy_map_as_expect, entropy_map_as_expect, entropy_map_as_expect]
  refine h.trans (add_le_add le_rfl ?_)
  calc (∑' t, ref t) * bitScale ≤ 1 * bitScale := by gcongr
       _ = bitScale := one_mul _


/-- **Stationary block laws.** A family of consecutive-block distributions is stationary when
deleting either the first or the last symbol of each nonempty block gives the law of the
shorter block.

Source: Y. Polyanskiy and Y. Wu, [*Information Theory: From Coding to
Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf), prepublication
version of August 16, 2024, §6.3, p. 109, for time-shift invariance of finite-dimensional
process laws. The two endpoint conditions here encode stationarity directly on
consecutive-block laws. -/
structure IsStationaryBlockLaw {α : Type*} (p : (n : ℕ) → PMF (Fin n → α)) : Prop where
  map_init (n : ℕ) : (p (n + 1)).map (fun x ↦ Fin.init x) = p n
  map_tail (n : ℕ) : (p (n + 1)).map (fun x ↦ Fin.tail x) = p n

/-- Shannon entropy in bits of the length-`n` law, with values in `[0,∞]`. -/
private noncomputable abbrev blockEntropyBits (p : (n : ℕ) → PMF (Fin n → ℕ)) (n : ℕ) : ℝ≥0∞ :=
  entropyBits (p n)

variable {p : (n : ℕ) → PMF (Fin n → ℕ)}

/-- The empty block has a unique outcome of mass one. -/
@[simp] private theorem blockEntropyBits_zero (p : (n : ℕ) → PMF (Fin n → ℕ)) :
    blockEntropyBits p 0 = 0 := by
  let x : Fin 0 → ℕ := Fin.elim0
  have uniq (f : (Fin 0 → ℕ) → ℝ≥0∞) : ∑' y, f y = f x :=
    tsum_eq_single x fun y h ↦ (h (Subsingleton.elim _ _)).elim
  have hx := (uniq (p 0)).symm.trans (p 0).tsum_coe
  unfold blockEntropyBits entropyBits
  rw [uniq _, hx]
  simp [surprisal]

/-- Enlarging a block cannot decrease its entropy, including for infinite entropy. -/
private theorem blockEntropyBits_monotone (hp : IsStationaryBlockLaw p) :
    Monotone (blockEntropyBits p) := by
  apply monotone_nat_of_le_succ
  intro n
  simpa only [blockEntropyBits, hp.map_init] using
    entropyBits_map_le (p (n + 1)) (fun x ↦ Fin.init x)

/-- Additive discrete concavity: apply strong subadditivity to the two endpoints given
the middle of a block, and identify the two overlapping laws by stationarity. -/
private theorem blockEntropyBits_concave (hp : IsStationaryBlockLaw p) (n : ℕ) :
    blockEntropyBits p (n + 2) + blockEntropyBits p n ≤
      blockEntropyBits p (n + 1) + blockEntropyBits p (n + 1) := by
  let front (k : ℕ) := (Fin.consEquiv (fun _ : Fin (k + 1) ↦ ℕ)).symm
  let back (k : ℕ) := (Fin.snocEquiv (fun _ : Fin (k + 1) ↦ ℕ)).symm
  let e := (front (n + 1)).trans ((Equiv.refl ℕ).prodCongr (back n))
  let q := (p (n + 2)).map e
  have hx : q.map (fun t ↦ (t.1, t.2.2)) = (p (n + 1)).map (front n) := by
    rw [← hp.map_init (n + 1)]
    simp only [q, PMF.map_comp]
    rfl
  have hy : q.map (fun t ↦ t.2) = (p (n + 1)).map (back n) := by
    rw [← hp.map_tail (n + 1)]
    simp only [q, PMF.map_comp]
    rfl
  have hz : q.map (fun t ↦ t.2.2) = p n := by
    calc _ = ((p (n + 2)).map (fun x ↦ Fin.tail x)).map (fun x ↦ Fin.init x) := by
           simp only [q, PMF.map_comp]; rfl
         _ = _ := by rw [hp.map_tail, hp.map_init]
  have h := entropyBits_strongSubadditivity q
  simpa only [hx, hy, hz, q, entropy_map_equiv, blockEntropyBits] using h

/-- Finite one-symbol entropy implies finite entropy at every block length. -/
private theorem blockEntropyBits_lt_top (hp : IsStationaryBlockLaw p)
    (h₁ : blockEntropyBits p 1 < ⊤) (n : ℕ) : blockEntropyBits p n < ⊤ := by
  cases n with
  | zero => simp
  | succ n =>
    induction n with
    | zero => exact h₁
    | succ n ih =>
      exact lt_of_le_of_lt ((le_self_add ..).trans (blockEntropyBits_concave hp n))
        (ENNReal.add_lt_top.mpr ⟨ih, ih⟩)

/-- The real entropy increments decrease at every step under finite one-symbol entropy. -/
private theorem blockEntropyBits_toReal_increment_le (hp : IsStationaryBlockLaw p)
    (h₁ : blockEntropyBits p 1 < ⊤) (n : ℕ) :
    (blockEntropyBits p (n + 2)).toReal - (blockEntropyBits p (n + 1)).toReal ≤
      (blockEntropyBits p (n + 1)).toReal - (blockEntropyBits p n).toReal := by
  have hf (k) := (blockEntropyBits_lt_top hp h₁ k).ne
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf _, hf _⟩)
    (blockEntropyBits_concave hp n)
  rw [ENNReal.toReal_add (hf _) (hf _), ENNReal.toReal_add (hf _) (hf _)] at h
  linarith

/-- With finite one-symbol entropy the ordinary, real-valued increment sequence is antitone. -/
private theorem blockEntropyBits_toReal_increment_antitone (hp : IsStationaryBlockLaw p)
    (h₁ : blockEntropyBits p 1 < ⊤) :
    Antitone fun n ↦ (blockEntropyBits p (n + 1)).toReal - (blockEntropyBits p n).toReal :=
  antitone_nat_of_succ_le (blockEntropyBits_toReal_increment_le hp h₁)

section
variable {A B : Type*}
/-- Expected information content of the second symbol given the first. A zero-mass
atom contributes zero, even when its first-coordinate marginal also vanishes. -/
private noncomputable def discreteConditionalEntropy (q : PMF (A × B)) : ℝ≥0∞ :=
  ∑' t, q t * surprisal (q t / (q.map Prod.fst) t.1)

private lemma fst_mass_eq_tsum (q : PMF (A × B)) (x : A) :
    (q.map Prod.fst) x = ∑' y, q (x, y) := by
  classical
  rw [PMF.map_apply, tsum_prod', tsum_comm]
  simp only [tsum_ite_eq']

/-- Split the information content on a positive-mass atom. -/
private lemma surprisal_eq_add_surprisal_div {a m : ℝ≥0∞} (ha : a ≠ 0)
    (ham : a ≤ m) (hm : m ≤ 1) : surprisal a = surprisal m + surprisal (a / m) := by
  have hm₀ := (pos_iff_ne_zero.mpr ha).trans_le ham
  have hmfin := ne_top_of_le_ne_top ENNReal.one_ne_top hm
  have hafin := ne_top_of_le_ne_top hmfin ham
  have hadiv : a / m ≠ 0 := by simp [ENNReal.div_eq_zero_iff, ha, hmfin]
  have hmr : 0 < m.toReal := ENNReal.toReal_pos hm₀.ne' hmfin
  have hm₁ : m.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hm
  have hratio : a.toReal / m.toReal ≤ 1 := (div_le_one hmr).2 (ENNReal.toReal_mono hmfin ham)
  rw [surprisal_of_ne_zero ha, surprisal_of_ne_zero hm₀.ne', surprisal_of_ne_zero hadiv,
    ENNReal.toReal_div, ← ENNReal.ofReal_add (neg_nonneg.mpr
      (Real.logb_nonpos one_lt_two hmr.le hm₁)) (neg_nonneg.mpr
      (Real.logb_nonpos one_lt_two (div_nonneg ENNReal.toReal_nonneg hmr.le) hratio)),
    Real.logb_div (ENNReal.toReal_pos ha hafin).ne' hmr.ne']
  congr 1
  ring

/-- **One-step chain rule**: joint entropy equals marginal plus conditional entropy,
including when one of the entropies is infinite. -/
private theorem discreteEntropy_eq_add_discreteConditionalEntropy (q : PMF (A × B)) :
    entropyBits q = entropyBits (q.map Prod.fst) + discreteConditionalEntropy q := by
  let m := q.map Prod.fst
  have hsplit (t : A × B) : q t * surprisal (q t) =
      q t * surprisal (m t.1) + q t * surprisal (q t / m t.1) := by
    by_cases ht : q t = 0
    · simp [ht]
    have hle : q t ≤ m t.1 := by
      rw [show m t.1 = ∑' y, q (t.1, y) from fst_mass_eq_tsum q t.1]
      exact le_tsum (fun y ↦ q (t.1, y)) t.2
    rw [surprisal_eq_add_surprisal_div ht hle (m.coe_le_one t.1), mul_add]
  have hmarg : (∑' t, q t * surprisal (m t.1)) = entropyBits m := by
    rw [tsum_prod']
    refine tsum_congr fun x ↦ ?_
    change (∑' y, q (x, y) * surprisal (m x)) = m x * surprisal (m x)
    rw [ENNReal.tsum_mul_right, ← fst_mass_eq_tsum]
  change (∑' t, q t * surprisal (q t)) = entropyBits m + ∑' t, q t * surprisal (q t / m t.1)
  simp only [hsplit, tsum_add, hmarg]


end

private theorem rate_of_decreasing_steps (H u : ℕ → ℝ) (h0 : H 0 = 0)
    (hstep : ∀ n, H (n + 1) = H n + u n) (hpos : ∀ n, 0 ≤ u n) (hu : Antitone u) :
    ∃ L : ℝ, 0 ≤ L ∧ Tendsto u atTop (𝓝 L) ∧
      Tendsto (fun n : ℕ ↦ H (n + 1) / (n + 1 : ℕ)) atTop (𝓝 L) ∧
      (∀ n, L ≤ u n ∧ u n ≤ H (n + 1) / (n + 1 : ℕ)) ∧
      Antitone (fun n : ℕ ↦ H (n + 1) / (n + 1 : ℕ)) := by
  have hsum (n : ℕ) : ∑ i ∈ range n, u i = H n := by
    induction n with
    | zero => simp [h0]
    | succ n ih => rw [sum_range_succ, ih, hstep]
  have hb : BddBelow (Set.range u) := ⟨0, by rintro _ ⟨i, rfl⟩; exact hpos i⟩
  have hlim := tendsto_atTop_ciInf hu hb
  have hav (n : ℕ) : u n ≤ H (n + 1) / (n + 1 : ℕ) := by
    apply (le_div_iff₀ (by positivity)).2
    rw [← hsum]
    calc u n * (n + 1 : ℕ) = ∑ _i ∈ range (n + 1), u n := by simp [mul_comm]
      _ ≤ _ := sum_le_sum fun i hi ↦ hu (by simpa using hi)
  refine ⟨_, le_ciInf hpos, hlim, ?_, fun n ↦ ⟨ciInf_le hb n, hav n⟩, ?_⟩
  · simpa only [Function.comp_def, hsum, div_eq_inv_mul] using
      hlim.cesaro.comp (tendsto_add_atTop_nat 1)
  · apply antitone_nat_of_succ_le
    intro n
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have hle := (le_div_iff₀ (by positivity)).1 ((hu (Nat.le_succ n)).trans (hav n))
    rw [hstep (n + 1)]
    push_cast at *
    linarith


/-- **One-step conditional entropy.** For the law of a discrete block of length $n + 1$, this is
$H(X_{n + 1}\mid X_1,\ldots,X_n)$ in bits: average the negative base-two logarithm of the last
symbol's conditional probability given its prefix. A zero-mass atom contributes zero, and the
empty prefix for $n=0$ gives the one-symbol entropy.

Source: Y. Polyanskiy and Y. Wu, [*Information Theory: From Coding to
Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf), prepublication
version of August 16, 2024, Definition 1.3 and §6.3, Theorem 6.3. -/
@[expose] noncomputable def blockPredictionEntropy (p : (n : ℕ) → PMF (Fin n → ℕ)) (n : ℕ) : ℝ≥0∞ :=
  let q := (p (n + 1)).map (fun x ↦ (Fin.init x, x (Fin.last n)))
  ∑' t, q t * surprisal (q t / (q.map Prod.fst) t.1)

/-- **Entropy rate of a discrete process.** Its rate is $L$ bits per symbol if the entropy of a
block of $n$ consecutive symbols divided by $n$ tends to $L$ as the positive block length tends
to infinity.

Source: Y. Polyanskiy and Y. Wu, [*Information Theory: From Coding to
Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf), prepublication
version of August 16, 2024, Definition 6.2. -/
@[expose] def HasEntropyRate (p : (n : ℕ) → PMF (Fin n → ℕ)) (L : ℝ≥0∞) : Prop :=
  Tendsto (fun n : ℕ ↦ entropyBits (p (n + 1)) / (n + 1 : ℕ)) atTop (𝓝 L)

private theorem block_chain (hp : IsStationaryBlockLaw p) (n : ℕ) :
    entropyBits (p (n + 1)) = entropyBits (p n) + blockPredictionEntropy p n := by
  let e := (Fin.snocEquiv (fun _ : Fin (n + 1) ↦ ℕ)).symm.trans (Equiv.prodComm _ _)
  let q := (p (n + 1)).map e
  have hfst : q.map Prod.fst = p n := by simp only [q, PMF.map_comp]; exact hp.map_init n
  have h := discreteEntropy_eq_add_discreteConditionalEntropy q
  rw [entropy_map_equiv _ e, hfst] at h
  exact h

/-- **Conditional entropy limit for a stationary process.** Suppose the consecutive block laws
are stationary, with countably many symbol values and finite one-symbol entropy. There is a
finite entropy rate $L$ in bits per symbol. The normalized block entropies $H(X^n)/n$ and
one-step conditional entropies $H(X_n\mid X^{n-1})$ both decrease to $L$, and at every
positive block length $n$ the conditional entropy is at most the normalized block entropy.

Source: Y. Polyanskiy and Y. Wu, [*Information Theory: From Coding to
Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf), prepublication
version of August 16, 2024, §6.3, Theorem 6.3(a)–(d), for the case of finite one-symbol
entropy. -/
theorem stationary_entropy_rate_limit (hp : IsStationaryBlockLaw p) (h₁ : entropyBits (p 1) < ⊤) :
    ∃ L : ℝ≥0∞, L < ⊤ ∧ HasEntropyRate p L ∧ Tendsto (blockPredictionEntropy p) atTop (𝓝 L) ∧
      Antitone (blockPredictionEntropy p) ∧
      Antitone (fun n : ℕ ↦ entropyBits (p (n + 1)) / (n + 1 : ℕ)) ∧
      ∀ n, L ≤ blockPredictionEntropy p n ∧
        blockPredictionEntropy p n ≤ entropyBits (p (n + 1)) / (n + 1 : ℕ) := by
  let H (n : ℕ) := (entropyBits (p n)).toReal
  let u (n : ℕ) := (blockPredictionEntropy p n).toReal
  have hfin (n : ℕ) : entropyBits (p n) ≠ ⊤ := (blockEntropyBits_lt_top hp h₁ n).ne
  have hufin (n : ℕ) : blockPredictionEntropy p n ≠ ⊤ := by
    have := hfin (n + 1)
    rw [block_chain hp, ENNReal.add_ne_top] at this
    exact this.2
  have step (n : ℕ) : H (n + 1) = H n + u n := by
    simp only [H, u, block_chain hp n, ENNReal.toReal_add (hfin _) (hufin _)]
  have hu : Antitone u := by
    intro a b hab
    have h := blockEntropyBits_toReal_increment_antitone hp h₁ hab
    change H (b+1) - H b ≤ H (a+1) - H a at h
    simpa only [step b, step a, add_sub_cancel_left] using h
  obtain ⟨L, hL, hpred, hav, hbound, hanti⟩ := rate_of_decreasing_steps H u
    (by change (blockEntropyBits p 0).toReal = 0; simp) step (fun _ ↦ ENNReal.toReal_nonneg) hu
  have eqU (n : ℕ) : ENNReal.ofReal (u n) = blockPredictionEntropy p n :=
    ENNReal.ofReal_toReal (hufin n)
  have eqH (n : ℕ) : ENNReal.ofReal (H (n + 1) / (n + 1 : ℕ)) =
      entropyBits (p (n + 1)) / (n + 1 : ℕ) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast]
    rw [show ENNReal.ofReal (H (n + 1)) = _ from ENNReal.ofReal_toReal (hfin _)]
  refine ⟨ENNReal.ofReal L, ENNReal.ofReal_lt_top, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [HasEntropyRate, eqH] using ENNReal.tendsto_ofReal hav
  · simpa only [eqU] using ENNReal.tendsto_ofReal hpred
  · exact fun a b h ↦ (eqU _ ▸ eqU _ ▸ ENNReal.ofReal_le_ofReal (hu h))
  · intro a b h
    simpa only [eqH] using ENNReal.ofReal_le_ofReal (hanti h)
  · intro n
    constructor
    · simpa only [eqU] using ENNReal.ofReal_le_ofReal (hbound n).1
    · simpa only [eqU, eqH] using ENNReal.ofReal_le_ofReal (hbound n).2

/-- **Existence of the stationary entropy rate.** For a stationary discrete process the
normalized entropy of a block has a limit in $[0,+\infty]$.

Source: Y. Polyanskiy and Y. Wu, [*Information Theory: From Coding to
Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf), prepublication
version of August 16, 2024, §6.3, Definition 6.2 and the normalized block limit in Theorem
6.3(d), pp. 109–110. The infinite one-symbol entropy case is proved here from block
monotonicity, without identifying the limit with a conditional entropy limit. -/
theorem IsStationaryBlockLaw.exists_entropyRate (hp : IsStationaryBlockLaw p) :
    ∃ L, HasEntropyRate p L := by
  by_cases hf : entropyBits (p 1) < ⊤
  · obtain ⟨L, -, hL, -⟩ := stationary_entropy_rate_limit hp hf
    exact ⟨L, hL⟩
  · have htop : blockEntropyBits p 1 = ⊤ := top_unique (le_of_not_gt hf)
    have hn (n : ℕ) : entropyBits (p (n + 1)) = ⊤ :=
      top_unique (htop ▸ blockEntropyBits_monotone hp (show 1 ≤ n + 1 by omega))
    refine ⟨⊤, ?_⟩
    simp only [HasEntropyRate, hn, ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top _)]
    exact tendsto_const_nhds

end InformationTheory
