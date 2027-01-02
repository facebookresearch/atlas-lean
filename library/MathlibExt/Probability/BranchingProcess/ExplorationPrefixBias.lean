/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.TotalProgeny
public import Mathlib.Probability.ConditionalProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prefix bias in a Galton–Watson forest of prescribed size

For $k>0$ initial roots, compare two laws on the *same* ordered iid offspring word.
Conditioning just its sum gives an exchangeable allocation. Conditioning the exploration
queue to hit zero for the first time at
the end instead biases every live prefix by its remaining queue size per remaining position.
The forest is represented by its exploration word; the sample space is not a space of trees.
When the requested size has zero mass, the two conditional measures are zero, not probability
laws. At positive mass the normalized restrictions are probability laws even for finite inputs.
-/

noncomputable section

namespace MathlibExt.Probability.GaltonWatson

open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal

private abbrev W (k n : ℕ) := {z : Fin n → ℕ | ∑ i, z i + k = n}
private abbrev H (k n : ℕ) := {z : Fin n → ℕ | ∑ i, z i + k = n ∧ IsFirstPassage k n z}
private abbrev iid (μ : Measure ℕ) (n : ℕ) := Measure.pi fun _ : Fin n ↦ μ
private abbrev head (m r : ℕ) (z : Fin (m + r) → ℕ) := fun i ↦ z (Fin.castAdd r i)
private abbrev rest (m r : ℕ) (z : Fin (m + r) → ℕ) := fun i ↦ z (Fin.natAdd m i)
private abbrev starts {m} (r : ℕ) (x : Fin m → ℕ) := {z | head m r z = x}
private abbrev queue {m} (k : ℕ) (x : Fin m → ℕ) := k + (∑ i, x i) - m

/-- **A prefix with work still to do.** Starting with $k$ ancestors, the queue has not
emptied at any strict prefix or at the end of this prefix. Checking its last value alone
is not enough: a word which already encountered an empty queue cannot be continued.

Source: S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations
and condensation*,
[§14, Lemma 14.2, (14.3)–(14.4), p. 62](https://arxiv.org/pdf/1112.0510v1#page=62).
The initial queue here may contain several roots. -/
@[expose] public def livePrefix {m : ℕ} (k : ℕ) (x : Fin m → ℕ) : Prop :=
  IsFirstPassage k m x ∧ m < k + ∑ i, x i

public instance instDecidableLivePrefix {m : ℕ} (k : ℕ) (x : Fin m → ℕ) :
    Decidable (livePrefix k x) :=
  inferInstanceAs (Decidable (IsFirstPassage k m x ∧ m < k + ∑ i, x i))

/-- **Prefix likelihood multiplier.** With $k>0$ roots, $m$ observed and $r>0$ remaining
entries, a live prefix with queue $q$ has multiplier $(m+r)q/(kr)$ compared with conditioning only on
the total sum. A prefix that has emptied the queue has multiplier zero. On impossible size
evidence the measure identity is zero on both sides; no probability ratio is asserted.

Source: Janson,
[§14, Lemmas 14.7 and 14.9, (14.7), (14.10), pp. 64–66](https://arxiv.org/pdf/1112.0510v1#page=65),
for one root; the forest extension is derived here. -/
@[expose] public def prefixBias {m : ℕ} (k r : ℕ) (x : Fin m → ℕ) : ℝ :=
  if livePrefix k x then
    ((m + r : ℕ) : ℝ) * ((k + (∑ i, x i) - m : ℕ) : ℝ) / ((k : ℝ) * r) else 0

private abbrev ps {n} (z : Fin n → ℕ) (j : ℕ) := ∑ i, if i.val < j then z i else 0
private lemma pass_iff {k n} (z : Fin n → ℕ) : IsFirstPassage k n z ↔ ∀ j < n, j < k + ps z j := by
  simp only [IsFirstPassage, Finset.mem_range, ps, sum_filter]
private lemma app_sum {m r} (x : Fin m → ℕ) (y : Fin r → ℕ) :
    ∑ i, Fin.append x y i = (∑ i, x i)+∑ i, y i := by simp [Fin.sum_univ_add]
private lemma ps_left {m r j} (x : Fin m → ℕ) (y : Fin r → ℕ) (hj : j ≤ m) :
    ps (Fin.append x y) j = ps x j := by
  rw [ps, Fin.sum_univ_add]; simp [ps, show ∀ i : Fin r, ¬m + i.val < j by intro i; omega]
private lemma ps_right {m r} (x : Fin m → ℕ) (y : Fin r → ℕ) (s : ℕ) :
    ps (Fin.append x y) (m + s) = (∑ i, x i) + ps y s := by
  rw [ps, Fin.sum_univ_add]; simp [ps, show ∀ i : Fin m, i.val < m + s by intro i; omega]

private lemma app_first {m r k} (hr : 0 < r) (x : Fin m → ℕ) (y : Fin r → ℕ) :
    Fin.append x y ∈ H k (m + r) ↔ livePrefix k x ∧ y ∈ H (queue k x) r := by
  change ((∑ i, Fin.append x y i) + k = m + r ∧ IsFirstPassage k (m + r) _) ↔ _
  rw [app_sum, pass_iff]; constructor
  · rintro ⟨total, all⟩
    have live : m < k+∑ i, x i := by
      have h := all (m + 0) (by omega); rw [ps_right] at h; simpa [ps] using h
    have early (j : ℕ) (hj : j < m) : j < k + ps x j := by
      simpa only [ps_left x y hj.le] using all j (by omega)
    refine ⟨⟨(pass_iff x).mpr early, live⟩, ?_, (pass_iff y).mpr ?_⟩
    · dsimp only [queue]; omega
    · intro s hs; have h := all (m + s) (by omega); rw [ps_right] at h; dsimp only [queue]; omega
  · rintro ⟨⟨early, live⟩, total, last⟩; dsimp only [queue] at total last
    refine ⟨by omega, ?_⟩; intro j hj; by_cases lt : j < m
    · rw [ps_left x y lt.le]; exact (pass_iff x).mp early _ lt
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt lt)
      rw [ps_right]; have h := (pass_iff y).mp last s (by omega); omega

private lemma append_law (μ : Measure ℕ) [IsFiniteMeasure μ] (m r : ℕ) :
    ((iid μ m).prod (iid μ r)).map (fun xy ↦ Fin.append xy.1 xy.2) = iid μ (m + r) := by
  apply Measure.ext_of_singleton; intro z
  have e : (fun xy : (Fin m → ℕ) × (Fin r → ℕ) ↦ Fin.append xy.1 xy.2) ⁻¹' {z} =
      {head m r z} ×ˢ {rest m r z} := by
    ext ⟨x, y⟩; change Fin.append x y = z ↔ x = head m r z ∧ y = rest m r z; constructor
    · intro h; subst z
      exact ⟨(funext fun i ↦ Fin.append_left x y i).symm,
        (funext fun i ↦ Fin.append_right x y i).symm⟩
    · rintro ⟨rfl, rfl⟩; exact Fin.append_castAdd_natAdd
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _), e,
    Measure.prod_prod, Measure.pi_singleton, Measure.pi_singleton, Measure.pi_singleton,
    Fin.prod_univ_add]

private lemma rect {m r : ℕ} (μ : Measure ℕ) [IsFiniteMeasure μ] (x : Fin m → ℕ)
    (A : Set (Fin (m + r) → ℕ)) (B : Set (Fin r → ℕ)) (e : ∀ y, Fin.append x y ∈ A ↔ y ∈ B) :
    (iid μ (m + r)).real (A ∩ starts r x) = (iid μ m).real {x} * (iid μ r).real B := by
  have pre : (fun xy : (Fin m → ℕ) × (Fin r → ℕ) ↦ Fin.append xy.1 xy.2) ⁻¹' (A ∩ starts r x) =
      {x} ×ˢ B := by
    ext ⟨u, v⟩; change (Fin.append u v ∈ A ∧ head m r (Fin.append u v) = x) ↔ u = x ∧ v ∈ B
    rw [show head m r (Fin.append u v) = u from funext fun i ↦ Fin.append_left u v i]; constructor
    · rintro ⟨h, rfl⟩; exact ⟨rfl, (e _).mp h⟩
    · rintro ⟨rfl, h⟩; exact ⟨(e _).mpr h, rfl⟩
  rw [← append_law μ m r, measureReal_def,
    Measure.map_apply (measurable_of_countable _) .of_discrete, pre, Measure.prod_prod,
    ENNReal.toReal_mul]; rfl

private lemma ballot (μ : Measure ℕ) [IsFiniteMeasure μ] (q r : ℕ) :
    (r : ℝ) * (iid μ r).real (H q r) = q * (iid μ r).real (W q r) := by
  simpa only [measureReal_def, H, W, iid, ENNReal.toReal_mul, ENNReal.toReal_natCast] using
    congrArg ENNReal.toReal (natCast_mul_measure_firstPassage μ q r)

private lemma given {α : Type*} [MeasurableSpace α] (P : Measure α) (s t : Set α)
    (ht : MeasurableSet t) :
    (cond P s).real t = P.real (s ∩ t) / P.real s := by
  rw [measureReal_def, cond_apply' ht, ENNReal.toReal_mul, ENNReal.toReal_inv]
  unfold Measure.real; ring

private lemma app_total {k m r} {x : Fin m → ℕ} (live : livePrefix k x) (y : Fin r → ℕ) :
    Fin.append x y ∈ W k (m + r) ↔ y ∈ W (queue k x) r := by
  change (∑ i, Fin.append x y i) + k = m + r ↔ (∑ i, y i) + (_ + _ - _) = r
  rw [app_sum]; have h := live.2; omega

/-- **Law of an ordered prefix before the terminal time.** Compare iid offspring conditioned
on first exhausting $k>0$ roots at step $m+r$ with the same word conditioned only on its
terminal sum. The first prefix probability is the second times its explicit queue multiplier.
A prefix that hit zero earlier has probability zero even if its final queue is positive.

Source: the prefix counting argument of Janson,
[§14, Lemma 14.9, (14.10), pp. 65–66](https://arxiv.org/pdf/1112.0510v1#page=65).
The source prescribes degrees on an embedded single-tree subtree and explores its vertices
first. Here the observations are an ordered prefix of the exploration word, possibly with
several roots. Positive size mass gives probabilities; otherwise both conditional masses vanish. -/
public theorem prefix_probability (μ : Measure ℕ) [IsFiniteMeasure μ] {k m r : ℕ} (hk : 0 < k)
    (hr : 0 < r) (x : Fin m → ℕ) :
    let P := Measure.pi fun _ : Fin (m + r) ↦ μ
    let S := {z : Fin (m + r) → ℕ | ∑ i, z i + k = m + r}
    let F := {z : Fin (m + r) → ℕ | ∑ i, z i + k = m + r ∧ IsFirstPassage k (m + r) z}
    let C := {z : Fin (m + r) → ℕ | (fun i ↦ z (Fin.castAdd r i)) = x}
    (cond P F).real C = prefixBias k r x * (cond P S).real C := by
  classical
  change (cond (iid μ (m + r)) (H k (m + r))).real (starts r x) =
    _ * (cond (iid μ (m + r)) (W k (m + r))).real (starts r x)
  rw [given _ _ _ .of_discrete, given _ _ _ .of_discrete]
  by_cases live : livePrefix k x
  · rw [rect μ x _ (H (queue k x) r) (fun y ↦ by simp only [app_first hr, live, true_and]),
      rect μ x _ _ (app_total live), prefixBias, ite_eq_left live]
    have a := ballot μ k (m + r); have b := ballot μ (queue k x) r
    have pk : (0 : ℝ) < k := Nat.cast_pos.mpr hk; have pr : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    have pn : (0 : ℝ) < (m + r : ℕ) := Nat.cast_pos.mpr (by omega)
    have eq1 : (iid μ (m + r)).real (H k (m + r)) =
        k * (iid μ (m + r)).real (W k (m + r)) / (m + r : ℕ) := by
      apply (eq_div_iff pn.ne').mpr; linarith only [a]
    have eq2 : (iid μ r).real (H (queue k x) r) =
        (queue k x : ℝ) * (iid μ r).real (W (queue k x) r) / r := by
      apply (eq_div_iff pr.ne').mpr; linarith only [b]
    rw [eq1, eq2]; change _ = ((m + r : ℕ) : ℝ) * (queue k x : ℝ) / _ * _
    by_cases z : (iid μ (m + r)).real (W k (m + r)) = 0
    · rw [z]; simp
    · field_simp
  · rw [prefixBias, ite_eq_right live, zero_mul,
      rect μ x _ ∅ (fun y ↦ by simp [app_first hr, live])]; simp

/-- **The whole prefix law is a tilt of the allocation prefix law.** The density depends
on whether the prefix is still live and on its endpoint queue. It is a density of ordered
words, so the pointwise formula also applies to any event or nonnegative statistic of them.

Source: derived from the prefix counting formula of Janson,
[§14, Lemma 14.9, (14.10), pp. 65–66](https://arxiv.org/pdf/1112.0510v1#page=65). -/
public theorem prefix_law (μ : Measure ℕ) [IsFiniteMeasure μ] {k m r : ℕ}
    (hk : 0 < k) (hr : 0 < r) :
    let P := Measure.pi fun _ : Fin (m + r) ↦ μ
    let T := fun (z : Fin (m + r) → ℕ) (i : Fin m) ↦ z (Fin.castAdd r i)
    ((cond P {z | ∑ i, z i + k = m + r ∧ IsFirstPassage k (m + r) z}).map T) =
      ((cond P {z | ∑ i, z i + k = m + r}).map T).withDensity
        (fun x ↦ ENNReal.ofReal (prefixBias k r x)) := by
  let A := cond (iid μ (m + r)) (H k (m + r)); let B := cond (iid μ (m + r)) (W k (m + r))
  change A.map (head m r) = (B.map (head m r)).withDensity _
  apply Measure.ext_of_singleton; intro x
  rw [withDensity_apply _ (measurableSet_singleton _), lintegral_singleton,
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  change A (starts r x) = _; have e := prefix_probability μ hk hr x
  change A.real (starts r x) = prefixBias k r x * B.real (starts r x) at e
  have pos : 0 ≤ prefixBias k r x := by unfold prefixBias; split_ifs <;> positivity
  rw [← ofReal_measureReal (μ := A), e, ENNReal.ofReal_mul pos, ofReal_measureReal]
  rfl

private lemma one_event (r d : ℕ) : starts r (fun _ : Fin 1 ↦ d) = {z | z 0 = d} := by
  ext z; constructor
  · intro h; exact congrFun h 0
  · intro h; funext i; have e : i = 0 := Subsingleton.elim _ _; subst i; exact h
private lemma one_bias {k r} (hk : 0 < k) (d : ℕ) :
    prefixBias k r (fun _ : Fin 1 ↦ d) =
      ((1 + r : ℕ) : ℝ) * ((k + d - 1 : ℕ) : ℝ) / ((k : ℝ) * r) := by
  classical
  have early : IsFirstPassage k 1 (fun _ ↦ d) := (pass_iff _).mpr (by
    intro j hj
    have e : j = 0 := by omega
    subst j; simpa [ps] using hk)
  unfold prefixBias livePrefix
  simp only [early, true_and, Finset.sum_const, card_univ, Fintype.card_fin, one_nsmul]
  split_ifs with h
  · rfl
  · rw [show k + d - 1 = 0 by omega]; simp

/-- **Root-degree bias for a forest.** For at least two total vertices the first degree $d$
is weighted by $n(k+d-1)/(k(n-1))$ relative to a coordinate of the exchangeable allocation.
On feasible size evidence for a single tree this reduces to $nd/(n-1)$: the root degree
has the size-biased law of an allocation coordinate. For a multi-root forest the first root may
instead be a leaf.

Source: Janson,
[§14, Lemma 14.7, (14.7), pp. 64–65](https://arxiv.org/pdf/1112.0510v1#page=64)
for one root. The offset $k-1$ follows here for a forest. -/
public theorem root_degree_probability (μ : Measure ℕ) [IsFiniteMeasure μ] {k r : ℕ} (hk : 0 < k)
    (hr : 0 < r) (d : ℕ) :
    let P := Measure.pi fun _ : Fin (1 + r) ↦ μ
    let S := {z : Fin (1 + r) → ℕ | ∑ i, z i + k = 1 + r}
    let F := {z : Fin (1 + r) → ℕ | ∑ i, z i + k = 1 + r ∧ IsFirstPassage k (1 + r) z}
    (cond P F).real {z | z 0 = d} =
      ((1 + r : ℕ) : ℝ) * ((k + d - 1 : ℕ) : ℝ) / ((k : ℝ) * r) *
        (cond P S).real {z | z 0 = d} := by
  have e := prefix_probability μ hk hr (fun _ : Fin 1 ↦ d)
  change (cond (iid μ _) (H k _)).real (starts r _) =
    prefixBias k r _ * (cond (iid μ _) (W k _)).real (starts r _) at e
  rwa [one_event, one_bias hk] at e

private lemma suffix_given {m r : ℕ} (μ : Measure ℕ) [IsFiniteMeasure μ] (x : Fin m → ℕ)
    {A : Set (Fin (m + r) → ℕ)} {B : Set (Fin r → ℕ)} (eq : ∀ y, Fin.append x y ∈ A ↔ y ∈ B)
    (pos : 0 < (iid μ m).real {x}) :
    (cond (iid μ (m + r)) (A ∩ starts r x)).map (rest m r) = cond (iid μ r) B := by
  apply Measure.ext_of_singleton; intro y
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  suffices h : (cond (iid μ (m + r)) (A ∩ starts r x)).real (rest m r ⁻¹' {y}) =
      (cond (iid μ r) B).real {y} by
    rw [← ofReal_measureReal, ← ofReal_measureReal (μ := cond (iid μ r) B), h]
  rw [given _ _ _ .of_discrete, given _ _ _ .of_discrete, rect μ x _ B eq]
  have e : (A ∩ starts r x) ∩ rest m r ⁻¹' {y} = (A ∩ rest m r ⁻¹' {y}) ∩ starts r x :=
    Set.inter_right_comm ..
  rw [e, rect μ x _ (B ∩ {y}) (fun z ↦ by
    change (_ ∧ rest m r (Fin.append x z) = y) ↔ (_ ∧ z = y)
    rw [eq, show rest m r (Fin.append x z) = z from funext (Fin.append_right x z)])]
  exact mul_div_mul_left _ _ pos.ne'

/-- **Conditional continuation after a live prefix.** If the observed prefix itself has
positive iid mass, the two conditional suffix laws are precisely the first-passage and
endpoint-only bridges from the current queue $q$ with $r$ entries left. This is an identity
of whole suffix measures, including the zero measure if the requested endpoint is impossible.

Source: derived from the remaining-allocation argument of Janson,
[§14, proof of Lemma 14.9, p. 66](https://arxiv.org/pdf/1112.0510v1#page=66). -/
public theorem continuation_laws (μ : Measure ℕ) [IsFiniteMeasure μ] {k m r : ℕ} (hr : 0 < r)
    (x : Fin m → ℕ) (live : livePrefix k x) (pos : 0 < (Measure.pi fun _ : Fin m ↦ μ).real {x}) :
    let P := Measure.pi fun _ : Fin (m + r) ↦ μ
    let R := Measure.pi fun _ : Fin r ↦ μ
    let q := k + (∑ i, x i) - m
    let C := {z : Fin (m + r) → ℕ | (fun i ↦ z (Fin.castAdd r i)) = x}
    let T := fun (z : Fin (m + r) → ℕ) i ↦ z (Fin.natAdd m i)
    let S := {z : Fin (m + r) → ℕ | ∑ i, z i + k = m + r}
    let F := {z : Fin (m + r) → ℕ | ∑ i, z i + k = m + r ∧ IsFirstPassage k (m + r) z}
    (cond (cond P F) C).map T = cond R {y | ∑ i, y i + q = r ∧ IsFirstPassage q r y} ∧
      (cond (cond P S) C).map T = cond R {y | ∑ i, y i + q = r} := by
  dsimp only
  rw [cond_cond_eq_cond_inter .of_discrete .of_discrete,
    cond_cond_eq_cond_inter .of_discrete .of_discrete]
  exact ⟨suffix_given μ x (fun y ↦ (app_first hr x y).trans (and_iff_right live)) pos,
    suffix_given μ x (app_total live) pos⟩

/-- **Next-offspring transition.** After a live prefix with positive iid mass, if $R>1$ entries
remain, the conditional mass of degree $d$ under first-passage conditioning is its mass
under sum conditioning times $R(q+d-1)/(q(R-1))$. These are probabilities on feasible data;
if the remaining endpoint is impossible both masses vanish. The factor kills a step that empties the
last active queue early, but allows a leaf when at least two vertices are waiting.

Source: conditional version derived here from Janson,
[§14, (14.7), (14.10), pp. 64–66](https://arxiv.org/pdf/1112.0510v1#page=65). -/
public theorem next_degree_probability (μ : Measure ℕ) [IsFiniteMeasure μ] {k m s : ℕ} (hs : 0 < s)
    (x : Fin m → ℕ) (live : livePrefix k x)
    (pos : 0 < (Measure.pi fun _ : Fin m ↦ μ).real {x}) (d : ℕ) :
    let r := 1 + s
    let q := k + (∑ i, x i) - m
    let P := Measure.pi fun _ : Fin (m + r) ↦ μ
    let C := {z : Fin (m + r) → ℕ | (fun i ↦ z (Fin.castAdd r i)) = x}
    let S := {z : Fin (m + r) → ℕ | ∑ i, z i + k = m + r}
    let F := {z : Fin (m + r) → ℕ | ∑ i, z i + k = m + r ∧ IsFirstPassage k (m + r) z}
    let D := {z : Fin (m + r) → ℕ | z (Fin.natAdd m 0) = d}
    (cond (cond P F) C).real D =
      (r : ℝ) * ((q + d - 1 : ℕ) : ℝ) / ((q : ℝ) * s) * (cond (cond P S) C).real D := by
  let r := 1 + s; let q := queue k x
  have hq : 0 < q := Nat.sub_pos_of_lt live.2
  have laws := continuation_laws μ (by omega : 0 < 1 + s) x live pos
  let D := {y : Fin r → ℕ | y 0 = d}
  let F := cond (cond (iid μ (m + r)) (H k (m + r))) (starts r x)
  let S := cond (cond (iid μ (m + r)) (W k (m + r))) (starts r x)
  have lift (P : Measure (Fin (m + r) → ℕ)) :
      (P.map (rest m r)).real D = P.real ((rest m r) ⁻¹' D) := by
    rw [measureReal_def, Measure.map_apply (measurable_of_countable _) (.of_discrete)]; rfl
  change F.real (rest m r ⁻¹' D) = _ * S.real (rest m r ⁻¹' D)
  rw [← lift, ← lift]; change (F.map (rest m r)).real D = _ * (S.map (rest m r)).real D
  have left : F.map (rest m r) = cond (iid μ r) (H q r) := laws.1
  have right : S.map (rest m r) = cond (iid μ r) (W q r) := laws.2
  rw [left, right]; exact root_degree_probability μ hq hs d

private lemma hit_mass (μ : Measure ℕ) [IsFiniteMeasure μ] (k n : ℕ) :
    (iid μ n).real (H k n) = hittingWeight (fun j ↦ μ.real {j}) k n := by
  rw [measureReal_def, measure_firstPassage]; unfold hittingWeight
  rw [ENNReal.toReal_sum (fun x _ ↦ ENNReal.prod_ne_top fun i _ ↦ measure_ne_top μ _)]
  simp only [ENNReal.toReal_prod, measureReal_def]
private lemma sum_mass (μ : Measure ℕ) [IsFiniteMeasure μ] (k n : ℕ) :
    (iid μ n).real (W k n) = walkWeight (fun j ↦ μ.real {j}) k n := by
  rw [measureReal_def, measure_walk]; unfold walkWeight
  rw [ENNReal.toReal_sum (fun x _ ↦ ENNReal.prod_ne_top fun i _ ↦ measure_ne_top μ _)]
  simp only [ENNReal.toReal_prod, measureReal_def]

/-- **Prefix probability from the remaining partition function.** For a live prefix, its
probability in the forest bridge is its iid weight times the remaining hitting weight,
divided by the full hitting weight. The allocation bridge has the same formula with the
terminal-sum weights instead. Both include offspring laws with missing degrees.

Source: Janson,
[§14, (14.9)–(14.10), pp. 65–66](https://arxiv.org/pdf/1112.0510v1#page=65),
for one root. The formula below uses the forest hitting and allocation weights. -/
public theorem prefix_weight_formulas (μ : Measure ℕ) [IsFiniteMeasure μ] {k m r : ℕ} (hr : 0 < r)
    (x : Fin m → ℕ) (live : livePrefix k x) :
    let P := Measure.pi fun _ : Fin (m + r) ↦ μ
    let S := {z : Fin (m + r) → ℕ | ∑ i, z i + k = m + r}
    let F := {z : Fin (m + r) → ℕ | ∑ i, z i + k = m + r ∧ IsFirstPassage k (m + r) z}
    let C := {z : Fin (m + r) → ℕ | (fun i ↦ z (Fin.castAdd r i)) = x}
    let w := fun d : ℕ ↦ μ.real {d}
    let q := k + (∑ i, x i) - m
    (cond P F).real C = (∏ i, w (x i)) * hittingWeight w q r / hittingWeight w k (m + r) ∧
      (cond P S).real C = (∏ i, w (x i)) * walkWeight w q r / walkWeight w k (m + r) := by
  have prod : (iid μ m).real {x} = ∏ i, μ.real {x i} := by
    rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]; rfl
  change (cond (iid μ _) (H k _)).real (starts r x) = _ ∧
    (cond (iid μ _) (W k _)).real (starts r x) = _
  rw [given _ _ _ .of_discrete, given _ _ _ .of_discrete,
    rect μ x _ (H (queue k x) r) (fun y ↦ by simp only [app_first hr, live, true_and]),
    rect μ x _ _ (app_total live), prod, hit_mass, hit_mass, sum_mass, sum_mass]; exact ⟨rfl, rfl⟩

end MathlibExt.Probability.GaltonWatson
