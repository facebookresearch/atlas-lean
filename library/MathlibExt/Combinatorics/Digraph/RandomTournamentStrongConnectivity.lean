/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.TournamentScoreSequence
public import MathlibExt.GraphTheory.TournamentStrongConnectivityShared
public import MathlibExt.Probability.RandomTournamentTwoStepObstructions
public import MathlibExt.Probability.Combinatorics.FairRandomSubset
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Strong connectivity in a random tournament

Independently orient each unordered pair of labels with a fair coin. Failure of strong
connectivity is equivalent to a proper nonempty set that beats its entire complement.
A source or sink explains most failures, with an exact overlap correction for a tournament
containing both. Once those cases are removed, the leading obstruction is a directed triangle
that beats, or loses to, every vertex in the rest of the tournament. Among such residual
failures the rest is strongly connected with probability tending to one.

The proof counts the first strongly connected component of the tournament. Dominating cuts
are nested, and splitting a cut separates the two internal tournaments from its cross bits.
For the lower bound we require the complementary tournament to be strong, making the marked
end unique for each direction (and the two directions disjoint above six labels). For the
upper bound we use the smaller extremal component and bound all sizes from four up together.
This is not a count of ordinary circular triads, which need not define a cut.

Source: A. Frieze and M. Karoński, *Introduction to Random Graphs*,
[§11.3, Exercise 11.3.4, p. 257](https://www.math.cmu.edu/~af1p/Book.pdf#page=267), for the
independent fair orientation model and the qualitative strong-connectivity statement.
The exact singleton term, residual equivalent and conditional two-block law are derived here.
-/

noncomputable section
open Finset Filter Topology Function Relation
open MathlibExt.Probability.Combinatorics.RandomSubset (fairLaw)
open MathlibExt.GraphTheory.TournamentStrongConnectivityShared
open MathlibExt.Probability.RandomTournamentTwoStepObstructions
  (Tournament ofBits probability probability_bits)
namespace MathlibExt.Combinatorics.RandomTournamentStrongConnectivity

@[local ext]
private lemma tournament_ext {α : Type*} {S T : Tournament α}
    (h : ∀ i j, S.edge i j = T.edge i j) : S = T := by
  cases S
  cases T
  congr
  funext i j
  exact h i j

private def pull {α β} (T : Tournament β) (f : α → β) (inj : Injective f) : Tournament α :=
  ⟨fun i j ↦ T.edge (f i) (f j), fun i ↦ T.loop (f i), fun i j ne ↦ T.flip (f i) (f j) (inj.ne ne)⟩

private def relabel {α β} (e : α ≃ β) : Tournament α ≃ Tournament β where
  toFun T := pull T e.symm e.symm.injective
  invFun T := pull T e e.injective
  left_inv T := by
    ext i j
    simp [pull]
  right_inv T := by
    ext i j
    simp [pull]

private def rev {α} : Tournament α ≃ Tournament α where
  toFun T := ⟨fun i j ↦ T.edge j i, T.loop, fun i j ne ↦ T.flip j i ne.symm⟩
  invFun T := ⟨fun i j ↦ T.edge j i, T.loop, fun i j ne ↦ T.flip j i ne.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **One bit per unordered pair.** Read the bit for the pair in increasing order.
Every resulting tournament is obtained in exactly one way.

Source: the fair orientation model in Frieze–Karoński,
[Exercise 11.3.4](https://www.math.cmu.edu/~af1p/Book.pdf#page=267). -/
@[expose] public def orientation {α : Type*} [LinearOrder α] :
    ({p : α × α // p.1 < p.2} → Bool) ≃ Tournament α where
  toFun b := ⟨fun i j ↦ if h : i < j then b ⟨(i, j), h⟩ else
      if k : j < i then !(b ⟨(j, i), k⟩) else false, by simp, by
    intro i j ne
    rcases lt_or_gt_of_ne ne with h | h <;> simp [h, h.not_gt]⟩
  invFun T p := T.edge p.1.1 p.1.2
  left_inv b := by
    funext p
    simp [p.2]
  right_inv T := by
    ext i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h]
    · simp [T.loop]
    · simp [h, h.not_gt, T.flip i j h.ne']

/-- **Finite enumeration by fair pair bits.** A bit vector in increasing-pair order
enumerates each labeled tournament exactly once.

Source: the independent orientation model of Frieze–Karoński,
[§11.3](https://www.math.cmu.edu/~af1p/Book.pdf#page=267). -/
public instance instFintypeTournament {α} [Fintype α] [LinearOrder α] : Fintype (Tournament α) :=
    Fintype.ofEquiv _ orientation

private instance {α} [LinearOrder α] : Nonempty (Tournament α) := ⟨orientation (fun _ ↦ true)⟩

private abbrev Tn n := Tournament (Fin n)

private def restrictT {α} (T : Tournament α) (s : Finset α) :=
    pull T (Subtype.val : s → α) Subtype.val_injective

private def cut {α} (T : Tournament α) (s : Finset α) := ∀ i ∈ s, ∀ j ∉ s, T.edge i j = true

private def Strong {α} [Fintype α] (T : Tournament α) := ∀ s : Finset α, cut T s → s = ∅ ∨ s = univ

private def tr (n : ℕ) (T : Tn n) := IsStronglyConnectedOn (fun i j ↦ T.edge i j = true) univ

private lemma opposite {α} (T : Tournament α) {i j} (h : T.edge i j = true) :
    T.edge j i = false := by
  have ne : i ≠ j := by
    rintro rfl
    simp [T.loop] at h
  simp [T.flip j i ne.symm, h]

private lemma strong_iff {α} [Fintype α] (T : Tournament α) :
    Strong T ↔ ∀ i j, ReflTransGen (fun x y ↦ T.edge x y = true) i j := by
  classical
  constructor
  · intro H i j
    let s := univ.filter (fun x ↦ ReflTransGen (fun a b ↦ T.edge a b = true) i x)
    have mem (x) : x ∈ s ↔ ReflTransGen (fun a b ↦ T.edge a b = true) i x := by
      simp [s]
    have c : cut T sᶜ := by
      intro x hx y hy
      have nx := mem_compl.mp hx
      have my : y ∈ s := by
        simpa using hy
      by_contra e
      have ne : y ≠ x := by
        rintro rfl
        contradiction
      have ar : T.edge y x = true := by
        cases q : T.edge x y <;> simp_all [T.flip y x ne]
      exact nx ((mem x).mpr (((mem y).mp my).tail ar))
    rcases H _ c with h | h
    · have a : s = univ := by
        simpa using congrArg (fun t : Finset α ↦ tᶜ) h
      exact (mem _).mp (a ▸ mem_univ _)
    · have ix := (mem i).mpr .refl
      have : i ∈ sᶜ := h ▸ mem_univ i
      exact (mem_compl.mp this ix).elim
  · intro h s c
    by_cases emp : s = ∅
    · exact Or.inl emp
    right
    apply eq_univ_of_forall
    intro x
    obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.mpr emp
    by_contra nx
    have stays {i j} (p : ReflTransGen (fun a b ↦ T.edge a b = true) i j) (hi : i ∉ s) : j ∉ s := by
      induction p with
      | refl =>
        exact hi
      | tail _ e ih =>
        intro hj
        have := opposite T (c _ hj _ ih)
        simp_all
    exact stays (h x y) nx hy

private lemma tr_iff {n} (T : Tn n) : tr n T ↔ Strong T := by
  simp [tr, IsStronglyConnectedOn, strong_iff]

private lemma nested {α} {T : Tournament α} {s t : Finset α} (a : cut T s) (b : cut T t) :
    s ⊆ t ∨ t ⊆ s := by
  classical
    by_contra! h
    obtain ⟨i, hi, ni⟩ := not_subset.mp h.1
    obtain ⟨j, hj, nj⟩ := not_subset.mp h.2
    have := opposite T (a i hi j nj)
    simp_all [b j hj i ni]

private lemma cut_rev {α} [Fintype α] [DecidableEq α] (T : Tournament α) (s : Finset α) :
    cut (rev T) s ↔ cut T sᶜ := by
  simp only [cut, rev, Equiv.coe_fn_mk, mem_compl, not_not]
  constructor <;> intro h i hi j hj <;> exact h j hj i hi

private lemma strong_rev {α} [Fintype α] (T : Tournament α) : Strong (rev T) ↔ Strong T := by
  classical
    have imp (R : Tournament α) (h : Strong R) : Strong (rev R) := by
      intro s c
      rcases h _ ((cut_rev ..).mp c) with e | e <;> have z :=
          congrArg (fun t : Finset α ↦ tᶜ) e <;> simp_all
  exact ⟨fun h ↦ imp _ h, imp _⟩

private lemma strong_relabel {α β} [Fintype α] [Fintype β] (e : α ≃ β) (T : Tournament α) :
    Strong (relabel e T) ↔ Strong T := by
  simp only [strong_iff]
  constructor
  · intro h i j
    simpa [Function.onFun] using (h (e i) (e j)).lift (p := fun a b ↦ T.edge a b =
        true) e.symm (by intro a b eb; exact eb)
  · intro h i j
    simpa [Function.onFun] using (h (e.symm i) (e.symm j)).lift (p := fun a b ↦
        (relabel e T).edge a b = true) e (by intro a b eb; simpa [Function.onFun, relabel,
        pull] using eb)

-- A nonempty set beating every vertex outside it, with strong restriction, is the first component.
private def first {α} (T : Tournament α) (s : Finset α) :=
    s.Nonempty ∧ cut T s ∧ Strong (restrictT T s)

private lemma first_le {α} {T : Tournament α} {s t : Finset α} (h : first T s)
    (c : cut T t) (ne : t.Nonempty) : s ⊆ t := by
  classical
  rcases nested h.2.1 c with yes | sub
  · exact yes
  let u := univ.filter (fun x : s ↦ x.val ∈ t)
  have nu : u.Nonempty := by
    obtain ⟨i, hi⟩ := ne
    exact ⟨⟨i, sub hi⟩, by simpa [u]⟩
  have cu : cut (restrictT T s) u := by
    intro i hi j hj
    exact c _ (by simpa [u] using hi) _ (by simpa [u] using hj)
  rcases h.2.2 u cu with e | e
  · exact (nu.ne_empty e).elim
  · intro x hx
    have : (⟨x, hx⟩ : s) ∈ u := e ▸ mem_univ _
    simpa [u] using this

private lemma first_exists {α} [Finite α] [Nonempty α] (T : Tournament α) : ∃ s, first T s := by
  classical
  let := Fintype.ofFinite α
  let ok (k : ℕ) := ∃ s : Finset α, s.card = k ∧ s.Nonempty ∧ cut T s
  have hh : ∃ k, ok k := ⟨_, univ, rfl, univ_nonempty, by simp [cut]⟩
  obtain ⟨s, hs, ne, c⟩ := Nat.find_spec hh
  refine ⟨s, ne, c, ?_⟩
  intro u cu
  by_cases emp : u = ∅
  · exact Or.inl emp
  right
  let t := u.map (Function.Embedding.subtype (·∈s))
  have ct : cut T t := by
    intro i hi j hj
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hi
    by_cases js : j ∈ s
    · exact cu a ha ⟨j, js⟩ (fun e ↦ hj (mem_map_of_mem _ e))
    · exact c _ a.property j js
  have card := Nat.find_min' hh (show ok t.card from ⟨t, rfl, (nonempty_iff_ne_empty.mpr emp).map,
      ct⟩)
  have eq : u.card = Fintype.card s := by
    rw [← hs] at card
    simpa [t] using le_antisymm (card_le_univ u) (by simpa [t] using card)
  exact eq_univ_of_card u eq

-- Separate a tournament into two induced tournaments and a rectangle of cross bits.

private def join {α β} (P : Tournament α) (Q : Tournament β) (b : α → β → Bool) :
    Tournament (α ⊕ β) where
  edge
    | .inl i, .inl j => P.edge i j
    | .inr i, .inr j => Q.edge i j
    | .inl i, .inr j => b i j
    | .inr j, .inl i => !(b i j)
  loop := by
    rintro (i | i)
    · exact P.loop _
    · exact Q.loop _
  flip := by
    rintro (i | i) (j | j) ne
    · exact P.flip i j (fun e ↦ ne (congrArg Sum.inl e))
    · simp
    · simp
    · exact Q.flip i j (fun e ↦ ne (congrArg Sum.inr e))

private def split {α} [DecidableEq α] (s : Finset α) [Fintype α] :
    Tournament α ≃ Tournament s × Tournament (sᶜ : Finset α) × (s → (sᶜ : Finset α) → Bool) := by
  let E : α ≃ s ⊕ (sᶜ : Finset α) := (Equiv.sumCompl (fun i ↦
      i ∈ s)).symm.trans (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight (fun i ↦
      (mem_compl).symm)))
  have inl (i) (hi : i ∈ s) : E i = .inl ⟨i, hi⟩ := by
    simp [E, Equiv.sumCompl, hi, Equiv.subtypeEquivRight, Equiv.subtypeEquiv]
  have inr (i) (hi : i ∉ s) : E i = .inr ⟨i, mem_compl.mpr hi⟩ := by
    simp [E, Equiv.sumCompl, hi, Equiv.subtypeEquivRight, Equiv.subtypeEquiv]
  refine ⟨fun T ↦ (restrictT T s, restrictT T sᶜ, fun i j ↦ T.edge i j), fun z ↦
      pull (join z.1 z.2.1 z.2.2) E E.injective, ?_, ?_⟩
  · intro T
    ext i j
    change (join _ _ _).edge (E i) (E j) = T.edge i j
    by_cases a : i ∈ s <;> by_cases b : j ∈ s
    · rw [inl i a, inl j b]
      rfl
    · rw [inl i a, inr j b]
      rfl
    · rw [inr i a, inl j b]
      exact (T.flip i j (fun eq ↦ a (eq ▸ b))).symm
    · rw [inr i a, inr j b]
      rfl
  · rintro ⟨P, Q, b⟩
    apply Prod.ext
    · ext i j
      change (join P Q b).edge (E i) (E j) = _
      rw [inl i i.2, inl j j.2]
      rfl
    · apply Prod.ext
      · ext i j
        change (join P Q b).edge (E i) (E j) = _
        rw [inr i (mem_compl.mp i.2), inr j (mem_compl.mp j.2)]
        rfl
      · funext i j
        change (join P Q b).edge (E i) (E j) = _
        rw [inl i i.2, inr j (mem_compl.mp j.2)]
        rfl

private lemma cut_split {α} [Fintype α] [DecidableEq α] (T : Tournament α) (s : Finset α) :
    cut T s ↔ (split s T).2.2 = fun _ _ ↦ true := by
  constructor
  · intro h
    funext i j
    exact h i i.2 j (mem_compl.mp j.2)
  · intro h i hi j hj
    exact congrFun (congrFun h ⟨i, hi⟩) ⟨j, mem_compl.mpr hj⟩
open scoped Classical in
private def prob {α : Type*} [Fintype α] (P : α → Prop) : ℝ :=
    ((univ.filter P).card : ℝ) / Fintype.card α
open scoped Classical in
private lemma sum_prob {α} [Fintype α] (P : α → Prop) :
    prob P = (∑ a, if P a then (1 : ℝ) else 0) / Fintype.card α := by
  classical simp [prob]

private lemma prob_congr {α} [Fintype α] {P Q : α → Prop} (e : ∀ a, P a ↔ Q a) :
    prob P = prob Q := by
  rw [show P = Q from funext (fun a ↦ propext (e a))]

private lemma prob_equiv {α β} [Fintype α] [Fintype β] (e : α ≃ β) (P : β → Prop) :
    prob P = prob (P ∘ e) := by
  classical rw [sum_prob, sum_prob, ← Equiv.sum_comp e, Fintype.card_congr e]
  rfl

private lemma prob_le {α} [Fintype α] {P Q : α → Prop} (h : ∀ a, P a → Q a) : prob P ≤ prob Q := by
  unfold prob
  gcongr
  exact h _

private lemma bounds {α} [Fintype α] (P : α → Prop) : 0 ≤ prob P ∧ prob P ≤ 1 := by
  classical
  constructor
  · unfold prob
    positivity
  · unfold prob
    by_cases emp : Fintype.card α = 0
    · simp [emp]
    apply (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero emp)).mpr
    exact_mod_cast card_le_univ _

private lemma all_prob {α} [Fintype α] [Nonempty α] : prob (fun _ : α ↦ True) = 1 := by
  simp [prob, (Fintype.card_pos (α := α)).ne']

private lemma prob_not {α} [Fintype α] [Nonempty α] (P : α → Prop) :
    prob (fun a ↦ ¬ P a) = 1 - prob P := by
  classical
  rw [sum_prob, sum_prob, eq_sub_iff_add_eq, ← add_div, ← sum_add_distrib]
  have p (a : α) : (if ¬ P a then (1 : ℝ) else 0) + (if P a then 1 else 0) = 1 := by
    split_ifs <;> simp_all
  apply (div_eq_iff (by exact_mod_cast (Fintype.card_pos (α := α)).ne')).mpr
  rw [one_mul, ← nsmul_one (Fintype.card α), ← card_univ (α := α), ← sum_const]
  apply sum_congr rfl
  intro a _
  by_cases h : P a <;> simp [h]

private lemma unions {α ι} [Fintype α] (s : Finset ι) (P : ι → α → Prop) :
    prob (fun a ↦ ∃ i ∈ s, P i a) ≤ ∑ i ∈ s, prob (P i) := by
  classical
  rw [sum_prob]
  simp_rw [sum_prob, ← sum_div]
  rw [sum_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro a _
  split_ifs with h
  · obtain ⟨i, hi, v⟩ := h
    calc
      (1 : ℝ) = (if P i a then 1 else 0) := by simp [v]
      _ ≤ _ := single_le_sum (f := fun j ↦ if P j a then (1 : ℝ) else 0)
        (fun j _ ↦ by split_ifs <;> norm_num) hi
  · positivity

private lemma disjoint_union {α ι} [Fintype α] (s : Finset ι) (P : ι → α → Prop) (d : ∀ a, ∀ i ∈ s,
    ∀ j ∈ s, P i a → P j a → i = j) : prob (fun a ↦ ∃ i ∈ s, P i a) = ∑ i ∈ s, prob (P i) := by
  classical
  rw [sum_prob]
  simp_rw [sum_prob, ← sum_div]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro a _
  split_ifs with h
  · obtain ⟨i, hi, v⟩ := h
    symm
    exact (sum_eq_single_of_mem i hi (f := fun j ↦ if P j a then (1 : ℝ) else 0) (fun j hj ne ↦
        ite_eq_right (fun p ↦ ne (d a j hj i hi p v)))).trans (ite_eq_left v)
  · push Not at h
    exact (sum_eq_zero (fun j hj ↦ ite_eq_right (h j hj))).symm

private def σ (n : ℕ) := prob (Strong : Tn n → Prop)

private lemma prob_strong {α} [Fintype α] [LinearOrder α] :
    prob (Strong : Tournament α → Prop) = σ (Fintype.card α) := by
  rw [σ, prob_equiv (relabel (Fintype.equivFin α))]
  exact prob_congr (fun _ ↦ (strong_relabel ..).symm)

private lemma split_prob {α} [Fintype α] [LinearOrder α] (s : Finset α) (L : Tournament s →
    Prop) (R : Tournament (sᶜ : Finset α) → Prop) :
    prob (fun T : Tournament α ↦ cut T s ∧ L (restrictT T s) ∧ R (restrictT T sᶜ)) = prob L *
        prob R * (1 / 2 : ℝ) ^ (s.card * (Fintype.card α - s.card)) := by
  classical
  let P (z : Tournament s × Tournament (sᶜ : Finset α) × (s → (sᶜ : Finset α) → Bool)) :=
      z.2.2 = (fun _ _ ↦ true) ∧ L z.1 ∧ R z.2.1
  have e : prob (fun T : Tournament α ↦ cut T s ∧ L (restrictT T s) ∧ R (restrictT T sᶜ)) =
      prob P := by
    rw [prob_equiv (split s) P]
    exact prob_congr (fun T ↦ and_congr_left' (cut_split T s))
  rw [e]
  unfold prob
  have seteq : univ.filter P = (univ.filter L) ×ˢ ((univ.filter R) ×ˢ {(fun _ _ ↦ true)}) := by
    ext ⟨a, b, c⟩
    simp [P]
    tauto
  have cards : (@Finset.filter _ P (fun a ↦ Classical.propDecidable _) univ).card =
      ((univ.filter L) ×ˢ ((univ.filter R) ×ˢ {(fun (_ : s) (_ : (sᶜ : Finset α)) ↦
      true)})).card := by
    congr 1
    ext ⟨a, b, c⟩
    simp [P]
    tauto
  rw [cards]
  simp only [card_product, card_singleton, mul_one, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_coe, card_compl, ← pow_mul]
  push_cast
  rw [mul_comm (Fintype.card α - s.card) s.card]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_pow, one_mul]
  ring

private def weight (n k : ℕ) := (n.choose k : ℝ) * (1 / 2 : ℝ) ^ (k * (n - k))

private lemma by_size {α} [Fintype α] [LinearOrder α] (k : ℕ) (P : Finset α → Tournament α →
    Prop) (q : ℝ) (h : ∀ s, s.card = k → prob (P s) = q) :
    (∑ s ∈ univ.powersetCard k, prob (P s)) = (Fintype.card α).choose k * q := by
  rw [sum_congr rfl (g := fun _ ↦ q) (fun s hs ↦ h s (mem_powersetCard.mp hs).2), sum_const,
    card_powersetCard, card_univ, nsmul_eq_mul]

private lemma first_mass {α} [Fintype α] [LinearOrder α] (s : Finset α) (ne : s.Nonempty) :
    prob (fun T : Tournament α ↦ first T s) = σ s.card * (1 / 2 : ℝ) ^ (s.card *
        (Fintype.card α - s.card)) := by
  have e := split_prob s Strong (fun _ ↦ True)
  rw [all_prob, prob_strong, Fintype.card_coe, mul_one] at e
  convert e using 1
  apply prob_congr
  intro T
  simp [first, ne]

private def headSize {α} (k : ℕ) (T : Tournament α) := ∃ s :
    Finset α, s.card = k ∧ first T s

private lemma head_mass {α} [Fintype α] [LinearOrder α] (k : ℕ) (hk : 0 < k) :
    prob (headSize (α := α) k) = weight (Fintype.card α) k * σ k := by
  have e := disjoint_union (univ.powersetCard (α := α) k) (fun s T ↦ first T s) (by
    intro T s _ t _ a b
    exact le_antisymm (first_le a b.2.1 b.1) (first_le b a.2.1 a.1))
  have eq := by_size (α := α) k (fun s T ↦ first T s) (σ k * (1 / 2 : ℝ) ^ (k *
      (Fintype.card α - k))) (fun s hs ↦ by rw [first_mass _ (card_pos.mp (hs ▸ hk)), hs])
  rw [eq] at e
  rw [← mul_assoc, mul_comm _ (σ k), mul_assoc] at e
  unfold weight
  rw [mul_comm _ (σ k), ← e]
  apply prob_congr
  intro T
  simp [headSize, mem_powersetCard]

private lemma full {α} [Fintype α] (T : Tournament α) : Strong (restrictT T univ) ↔ Strong T := by
  let e : (univ : Finset α) ≃ α := ⟨Subtype.val, fun x ↦ ⟨x, mem_univ _⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  change Strong (restrictT T univ) ↔ _
  rw [← strong_relabel e (restrictT T univ)]
  rfl

private lemma size_unique {α} (T : Tournament α) {j k} (a : headSize j T)
    (b : headSize k T) : j = k := by
  classical
    obtain ⟨s, rfl, c⟩ := a
    obtain ⟨t, rfl, d⟩ := b
    rw [le_antisymm (first_le c d.2.1 d.1) (first_le d c.2.1 c.1)]

private lemma head_full {α} [Fintype α] [Nonempty α] (T : Tournament α) :
    headSize (Fintype.card α) T ↔ Strong T := by
  constructor
  · rintro ⟨s, he, h⟩
    rw [eq_univ_of_card s he] at h
    exact (full T).mp h.2.2
  · intro h
    exact ⟨univ, card_univ, univ_nonempty, by simp [cut], (full T).mpr h⟩

private lemma recurrence (n : ℕ) : σ (n + 1) = 1 - ∑ j ∈ range n, weight (n + 1) (j + 1) * σ (j +
    1) := by
  have e := disjoint_union (range (n + 1)) (fun k (T : Tn (n + 1)) ↦ headSize (k +
      1) T) (fun T i _ j _ a b ↦ Nat.succ.inj (size_unique T a b))
  have yes (T : Tn (n + 1)) : ∃ j ∈ range (n + 1), headSize (j + 1) T := by
    obtain ⟨s, h⟩ := first_exists T
    have a := card_pos.mpr h.1
    have b := card_le_univ s
    simp only [Fintype.card_fin] at b
    exact ⟨s.card - 1, mem_range.mpr (by omega), s, by omega, h⟩
  rw [prob_congr (fun T ↦ iff_true_intro (yes T)), all_prob, sum_range_succ] at e
  have z : prob (headSize (α := Fin (n + 1)) (n + 1)) = σ (n + 1) :=
      prob_congr (fun T ↦ by simpa using head_full T)
  rw [z] at e
  simp_rw [head_mass _ (Nat.succ_pos _), Fintype.card_fin] at e
  linarith

private lemma s1 : σ 1 = 1 := by
  simpa using recurrence 0

private lemma s2 : σ 2 = 0 := by
  rw [recurrence 1]
  norm_num [sum_range_succ, weight, s1, Nat.choose]

private lemma s3 : σ 3 = 1 / 4 := by
  rw [recurrence 2]
  norm_num [sum_range_succ, weight, s1, s2, Nat.choose]

private def src {α} (T : Tournament α) := ∃ i, cut T {i}

private def snk {α} (T : Tournament α) := src (rev T)

private lemma cut_one {α} (T : Tournament α) (i : α) :
    cut T {i} ↔ ∀ j, j ≠ i → T.edge i j = true := by
  classical
  simp [cut]

private lemma unique_src {α} (T : Tournament α) {i j : α} (a : cut T {i}) (b : cut T {j}) :
    i = j := by
  classical
  by_contra ne
  have p := (cut_one ..).mp a j (Ne.symm ne)
  have q := (cut_one ..).mp b i ne
  rw [opposite T p] at q
  contradiction

private lemma prob_src {α} [Fintype α] [LinearOrder α] :
    prob (src (α := α)) = weight (Fintype.card α) 1 := by
  have e := disjoint_union (univ : Finset α) (fun i T ↦ cut T {i}) (fun T _ _ _ _ ↦ unique_src T)
  have row (i : α) : prob (fun T : Tournament α ↦ cut T {i}) = (1 /
      2 : ℝ) ^ (Fintype.card α - 1) := by
    have z := split_prob {i} (fun _ ↦ True) (fun _ ↦ True)
    simpa [all_prob] using z
  simp_rw [row] at e
  convert e using 1
  · apply prob_congr
    intro T
    simp [src]
  · simp [weight]

private lemma prob_snk {α} [Fintype α] [LinearOrder α] :
    prob (snk (α := α)) = weight (Fintype.card α) 1 := by
  rw [← prob_src]
  exact (prob_equiv rev src).symm

-- With at least two vertices, under a singleton source cut, every sink is in the complement. This
-- counts the source/sink overlap without treating the arc joining them as two independent bits.
private lemma snk_out {α} [Fintype α] [LinearOrder α] (T : Tournament α) (i : α) (c : cut T {i})
    (hn : 2 ≤ Fintype.card α) : snk T ↔ snk (restrictT T ({i}ᶜ : Finset α)) := by
  have act (j : α) (ne : j ≠ i) := (cut_one ..).mp c j ne
  have obt : ∃ j : α, j ≠ i := by
    by_contra! h
    have : (univ : Finset α) = {i} := eq_singleton_iff_unique_mem.mpr ⟨mem_univ _, fun j _ ↦ h j⟩
    have z := congrArg Finset.card this
    simp only [card_univ, card_singleton] at z
    omega
  constructor
  · rintro ⟨j, h⟩
    have s := (cut_one ..).mp h
    have ne : j ≠ i := by
      rintro rfl
      obtain ⟨l, hl⟩ := obt
      have bad := s l hl
      change T.edge l j = true at bad
      rw [opposite _ (act l hl)] at bad
      contradiction
    refine ⟨⟨j, by simpa using ne⟩, (cut_one ..).mpr (fun l hl ↦ ?_)⟩
    exact s _ (fun e ↦ hl (Subtype.ext e))
  · rintro ⟨j, h⟩
    refine ⟨j.val, (cut_one ..).mpr (fun l hl ↦ ?_)⟩
    by_cases eq : l = i
    · subst l
      exact act j (fun eq ↦ mem_compl.mp j.2 (mem_singleton.mpr eq))
    · exact (cut_one ..).mp h ⟨l, by simpa using eq⟩ (fun e ↦ hl (congrArg Subtype.val e))

private lemma both_mass {n} (hn : 2 ≤ n) :
    prob (fun T : Tn n ↦ src T ∧ snk T) = n * (n - 1 : ℝ) * (1 / 2 : ℝ) ^ (2 * n - 3) := by
  have e := disjoint_union (univ : Finset (Fin n)) (fun i (T : Tn n) ↦ cut T {i} ∧
      snk T) (fun T _ _ _ _ a b ↦ unique_src T a.1 b.1)
  have rows (i : Fin n) : prob (fun T : Tn n ↦ cut T {i} ∧ snk T) = weight (n - 1) 1 * (1 /
      2 : ℝ) ^ (n - 1) := by
    have z := split_prob {i} (fun _ ↦ True) snk
    rw [all_prob, one_mul, prob_snk, Fintype.card_coe, card_compl, card_singleton, Fintype.card_fin,
      one_mul] at z
    rw [← z]
    apply prob_congr
    intro T
    constructor
    · rintro ⟨a, b⟩
      exact ⟨a, trivial, (snk_out T i a (by simpa using hn)).mp b⟩
    · rintro ⟨a, _, b⟩
      exact ⟨a, (snk_out T i a (by simpa using hn)).mpr b⟩
  simp_rw [rows] at e
  rw [show prob (fun T : Tn n ↦ src T ∧ snk T) = _ from (prob_congr (Q := fun T : Tn n ↦ ∃ i ∈ univ,
    cut T {i} ∧ snk T) (fun T ↦ by simp [src, exists_and_right])), e]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, weight, Nat.choose_one_right,
    one_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [mul_assoc ((n : ℝ) - 1), ← pow_add, show n - 1 - 1 + (n - 1) = 2 * n - 3 by omega, mul_assoc]

private lemma or_prob {α} [Fintype α] (P Q : α → Prop) :
    prob (fun a ↦ P a ∨ Q a) = prob P + prob Q - prob (fun a ↦ P a ∧ Q a) := by
  simp_rw [sum_prob]
  rw [← add_div, ← sub_div, ← sum_add_distrib, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro a _
  by_cases p : P a <;> by_cases q : Q a <;> simp [p, q]

-- `ofBits` stores the pair bits by the larger label, `orientation` by the increasing pair.
private def pairIndex (n : ℕ) : {p : Fin n × Fin n // p.1 < p.2} ≃ (j : Fin n) × Fin j.val where
  toFun p := ⟨p.1.2, ⟨p.1.1.val, p.2⟩⟩
  invFun k := ⟨(⟨k.2.val, k.2.isLt.trans k.1.isLt⟩, k.1), k.2.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def bitsEquiv (n : ℕ) : (((j : Fin n) × Fin j.val) → Bool) ≃ Tournament (Fin n) :=
  ((pairIndex n).symm.arrowCongr (Equiv.refl Bool)).trans orientation

private lemma bitsEquiv_apply {n} (w : ((j : Fin n) × Fin j.val) → Bool) :
    bitsEquiv n w = ofBits w := by
  ext i j
  rfl

-- The library's uniform probability of labeled tournaments is the counting ratio used below.
private lemma probability_eq {n} (P : Tournament (Fin n) → Prop) : probability n P = prob P := by
  classical
  have e : P ∘ bitsEquiv n = fun w ↦ P (ofBits w) := funext fun w ↦ by
    rw [comp_apply, bitsEquiv_apply]
  rw [probability_bits, prob_equiv (bitsEquiv n), e, prob, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- **A source or a sink.** A single label beats all other labels or loses to them all.

Source: derived here for Frieze–Karoński
[§11.3](https://www.math.cmu.edu/~af1p/Book.pdf#page=267). -/
public def endpoint {n} (T : Tournament (Fin n)) := src T ∨ snk T

/-- **Failure of strong connectivity.** Directed reachability is tested on all labels,
using the induced strong-connectivity predicate also used for proper subtournaments.

Source: Frieze–Karoński [Exercise 11.3.4](https://www.math.cmu.edu/~af1p/Book.pdf#page=267). -/
@[expose] public def fails {n} (T : Tournament (Fin n)) :=
    ¬ IsStronglyConnectedOn (fun a b ↦ T.edge a b = true) univ

/-- **Exact singleton contribution.** Let $n\ge2$. Sources and sinks are each unique when present;
the subtraction counts assignments with both, including their one shared arc only once.

Source: derived here for Frieze–Karoński
[§11.3](https://www.math.cmu.edu/~af1p/Book.pdf#page=267). -/
public theorem endpoint_probability {n : ℕ} (hn : 2 ≤ n) :
    probability n endpoint =
      2 * n * (1 / 2 : ℝ) ^ (n - 1) - n * (n - 1 : ℝ) * (1 / 2 : ℝ) ^ (2 * n - 3) := by
  rw [probability_eq]
  unfold endpoint
  rw [or_prob, prob_src, prob_snk, both_mass hn]
  simp [weight]
  ring

private def two {α} [Fintype α] [DecidableEq α] (T : Tournament α) (s : Finset α) :=
    first T s ∧ first (rev T) sᶜ

private lemma restrict_rev {α} (T : Tournament α) (s : Finset α) :
    restrictT (rev T) s = rev (restrictT T s) := rfl

-- A strong block on each side leaves only one proper dominating cut.
private lemma two_mass {n} (k : ℕ) (hk : 0 < k) (kn : k < n) :
    prob (fun T : Tn n ↦ ∃ s : Finset (Fin n), s.card = k ∧ two T s) = weight n k * σ k *
        σ (n - k) := by
  let S := (univ : Finset (Fin n)).powersetCard k
  have e := disjoint_union S (fun s (T : Tn n) ↦ two T s) (fun T i _ j _ a b ↦
      le_antisymm (first_le a.1 b.1.2.1 b.1.1) (first_le b.1 a.1.2.1 a.1.1))
  have row (s : Finset (Fin n)) (sz : s.card = k) :
      prob (fun T : Tn n ↦ two T s) = σ k * σ (n - k) * (1 / 2 : ℝ) ^ (k * (n - k)) := by
    have a : s.Nonempty := card_pos.mp (sz ▸ hk)
    have b : (sᶜ : Finset (Fin n)).Nonempty :=
        card_pos.mp (by rw [card_compl, Fintype.card_fin, sz]; omega)
    have z := split_prob s Strong Strong
    rw [prob_strong, prob_strong, Fintype.card_coe, Fintype.card_coe, card_compl, Fintype.card_fin,
      sz] at z
    rw [← z]
    apply prob_congr
    intro T
    simp [two, first, a, b, cut_rev, restrict_rev, strong_rev]
    tauto
  rw [show prob (fun T : Tn n ↦ ∃ s : Finset (Fin n), s.card = k ∧ two T s) = _ from
    prob_congr (Q := fun T ↦ ∃ s ∈ S, two T s) (fun T ↦ by simp [S, mem_powersetCard]), e,
    by_size k _ _ row]
  simp [weight]
  ring

private lemma endpoint_fail {n} (hn : 2 ≤ n) (T : Tn n) : endpoint T → fails T := by
  have no (R : Tn n) (c : src R) : ¬ Strong R := by
    rintro h
    obtain ⟨i, hi⟩ := c
    rcases h {i} hi with e | e <;> have z :=
        congrArg Finset.card e <;> simp only [card_univ, card_singleton, card_empty,
        Fintype.card_fin] at z <;> omega
  intro h
  change ¬ tr n T
  rw [tr_iff]
  rcases h with a | b
  · exact no T a
  · exact fun s ↦ no _ b ((strong_rev T).mpr s)

private def res {n} (T : Tn n) := fails T ∧ ¬ endpoint T

private def piece {n} (T : Tn n) := ∃ s : Finset (Fin n), s.card = 3 ∧ two T s

private def good {n} (T : Tn n) := piece T ∨ piece (rev T)

private lemma piece_res {n} (hn : 6 ≤ n) (T : Tn n) (v : piece T) : res T := by
  obtain ⟨s, sz, a, b⟩ := v
  have z : (sᶜ : Finset (Fin n)).card = n - 3 := by
    rw [card_compl, Fintype.card_fin, sz]
  have dl (R : Tn n) (t : Finset (Fin n)) (Ht : first R t) (large : 2 ≤ t.card) : ¬ src R := by
    rintro ⟨j, c⟩
    have h := card_le_card (first_le Ht c (singleton_nonempty j))
    rw [card_singleton] at h
    omega
  refine ⟨?_, fun x ↦ x.elim (dl _ _ a (by omega)) (dl _ _ b (by omega))⟩
  change ¬ tr n T
  rw [tr_iff]
  intro H
  rcases H s a.2.1 with e | e <;> have q :=
      congrArg Finset.card e <;> simp only [card_univ, card_empty, Fintype.card_fin, sz] at q <;>
      omega

private lemma rev_res {n} (T : Tn n) : res (rev T) ↔ res T := by
  change (¬ tr n (rev T) ∧ ¬(snk T ∨ src T)) ↔ ¬ tr n T ∧ ¬(src T ∨ snk T)
  rw [tr_iff, tr_iff, strong_rev, or_comm]

private lemma good_res {n} (hn : 6 ≤ n) (T : Tn n) : good T → res T :=
    fun h ↦ h.elim (piece_res hn T) (fun b ↦ (rev_res T).mp (piece_res hn _ b))

private lemma good_mass {n} (hn : 6 < n) :
    prob (good (n := n)) = weight n 3 * (1 / 2 : ℝ) * σ (n - 3) := by
  have p := two_mass (n := n) 3 (by decide) (by omega)
  change prob piece = _ at p
  have zero (T : Tn n) : ¬(piece T ∧ piece (rev T)) := by
    rintro ⟨⟨s, sz, hs⟩, ⟨t, tz, ht⟩⟩
    have eq := le_antisymm (first_le hs.2 ht.1.2.1 ht.1.1) (first_le ht.1 hs.2.2.1 hs.2.1)
    have z := congrArg Finset.card eq
    change sᶜ = t at eq
    rw [card_compl, Fintype.card_fin, sz, tz] at z
    omega
  have zz : prob (fun T : Tn n ↦ piece T ∧ piece (rev T)) = 0 := by
    rw [prob_congr (Q := fun _ ↦ False) (fun t ↦ iff_false_intro (zero t))]
    simp [prob]
  unfold good
  rw [or_prob, zz, show prob (fun T : Tn n ↦ piece (rev T)) = prob (piece (n := n)) from
    (prob_equiv rev piece).symm, p, s3]
  ring

private def halfRange (n lo : ℕ) := Icc lo (n / 2)

private lemma small_head {n} (hn : 0 < n) (T : Tn n) (fail : fails T) :
    ∃ k ∈ halfRange n 1, headSize k T ∨ headSize k (rev T) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨s, a⟩ := first_exists T
  obtain ⟨t, b⟩ := first_exists (rev T)
  have ns : ¬ Strong T := fun h ↦ fail ((tr_iff T).mpr h)
  have tne : t ≠ univ := by
    intro eq
    subst t
    exact ns ((strong_rev T).mp ((full _).mp b.2.2))
  have sub := first_le a ((cut_rev T t).mp b.2.1) (nonempty_iff_ne_empty.mpr (fun emp ↦
      tne (by simpa using congrArg (fun s : Finset (Fin n) ↦ sᶜ) emp)))
  have card := card_le_card sub
  simp only [card_compl, Fintype.card_fin] at card
  have bound := card_le_univ t
  simp only [Fintype.card_fin] at bound
  have ha := card_pos.mpr a.1
  have hb := card_pos.mpr b.1
  by_cases le : s.card ≤ n / 2
  · exact ⟨_, mem_Icc.mpr ⟨ha, le⟩, Or.inl ⟨s, rfl, a⟩⟩
  · exact ⟨_, mem_Icc.mpr ⟨hb, by omega⟩, Or.inr ⟨t, rfl, b⟩⟩

private lemma head_one {n} (T : Tn n) : headSize 1 T → src T := by
  rintro ⟨s, sz, h⟩
  obtain ⟨i, rfl⟩ := card_eq_one.mp sz
  exact ⟨i, h.2.1⟩

private lemma union_bound {n lo} (lo1 : 0 < lo) :
    prob (fun T : Tn n ↦ ∃ k ∈ halfRange n lo, headSize k T ∨ headSize k (rev T)) ≤
    ∑ k ∈ halfRange n lo, 2 * weight n k * σ k := by
  apply (unions ..).trans
  apply sum_le_sum
  intro k hk
  have hp := (mem_Icc.mp hk).1
  have e := head_mass (α := Fin n) k (by omega)
  simp only [Fintype.card_fin] at e
  rw [or_prob, show prob (fun T : Tn n ↦ headSize k (rev T)) = prob (headSize (α := Fin n) k) from
    (prob_equiv rev (headSize k)).symm, e]
  have h := (bounds (fun T : Tn n ↦ headSize k T ∧ headSize k (rev T))).1
  linarith

private lemma residual_bound {n} (hn : 0 < n) :
    prob (res (n := n)) ≤ ∑ k ∈ halfRange n 2, 2 * weight n k * σ k := by
  apply le_trans (prob_le (Q := fun T ↦ ∃ k ∈ halfRange n 2,
      headSize k T ∨ headSize k (rev T)) ?_) (union_bound (by decide))
  intro T h
  obtain ⟨k, hk, o⟩ := small_head hn T h.1
  have m := mem_Icc.mp hk
  have ne : k ≠ 1 := by
    rintro rfl
    exact h.2 (o.imp (head_one _) (head_one _))
  exact ⟨k, mem_Icc.mpr ⟨by omega, m.2⟩, o⟩

private lemma split_fails {n} (hn : 2 ≤ n) :
    prob (fails (n := n)) = prob (endpoint (n := n)) + prob (res (n := n)) := by
  have eq (T : Tn n) : fails T ↔ endpoint T ∨ res T := by
    by_cases h : endpoint T <;> simp [h, res, endpoint_fail hn T]
  rw [prob_congr eq, or_prob, show prob (fun T : Tn n ↦ endpoint T ∧ res T) =
    0 by rw [prob_congr (Q := fun _ ↦ False) (fun T ↦ by simp [res]; tauto)]; simp [prob]]
  ring

private def g (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

private def lead (n : ℕ) := weight n 3 / 2

private def singleScale (n : ℕ) := 2 * n * (1 / 2 : ℝ) ^ (n - 1)

private def err (n : ℕ) := (2 ^ 38 : ℝ) * (n : ℝ) ^ 10 * g n ^ 4

private lemma shift {n k d} (hd : d ≤ k * n) : (1 / 2 : ℝ) ^ (k * n - d) = 2 ^ d * g n ^ k := by
  unfold g
  rw [← pow_mul, Nat.mul_comm n k, ← Nat.sub_add_cancel hd, pow_add]
  ring_nf
  simp

private lemma exp3 (n : ℕ) (hn : 3 ≤ n) : lead n = 256 * (n.choose 3 : ℝ) * g n ^ 3 := by
  unfold lead weight
  rw [show 3 * (n - 3) = 3 * n - 9 by omega, shift (by omega)]
  ring

private lemma exp1 (n : ℕ) (hn : 1 ≤ n) : singleScale n = 4 * (n : ℝ) * g n := by
  unfold singleScale
  rw [show n - 1 = 1 * n - 1 by omega, shift (by omega)]
  ring

private lemma single_exact (n : ℕ) (hn : 2 ≤ n) :
    prob (endpoint (n := n)) = singleScale n - 8 * n * (n - 1 : ℝ) * g n ^ 2 := by
  have e := (probability_eq _).symm.trans (endpoint_probability hn)
  rw [shift (show 3 ≤ 2 * n by omega)] at e
  unfold singleScale
  rw [e]
  ring

private lemma g_pos (n) : 0 < g n := by
  unfold g
  positivity

private lemma g_le (n) : g n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

private lemma decay (d : ℕ) : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ d * g n) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one d (by norm_num) (by norm_num)

-- For sizes 4 through 9 use a polynomial binomial bound. For sizes at least 10
-- and at most n/2 the cut costs at least 5n bits, enough even against 2^n subsets.
private lemma tail_one {n k : ℕ} (hn : 10 ≤ n) (hk : k ∈ halfRange n 4) :
    weight n k ≤ (2 ^ 36 : ℝ) * n ^ 9 * g n ^ 4 := by
  have b := mem_Icc.mp hk
  have nn : (1 : ℝ) ≤ n := by
    exact_mod_cast (show 1 ≤ n by omega)
  by_cases small : k ≤ 9
  · have a : (n.choose k : ℝ) ≤ (n : ℝ) ^ 9 :=
        (show (n.choose k : ℝ) ≤ (n : ℝ) ^ k by exact_mod_cast Nat.choose_le_pow n k).trans
        (pow_le_pow_right₀ nn small)
    have e : 4 * (n - 9) ≤ k * (n - k) := Nat.mul_le_mul b.1 (by omega)
    have q : (1 / 2 : ℝ) ^ (k * (n - k)) ≤ (1 / 2 : ℝ) ^ (4 * (n - 9)) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) e
    rw [show 4 * (n - 9) = 4 * n - 36 by omega, shift (by omega)] at q
    unfold weight
    calc
      _ ≤ (n : ℝ) ^ 9 * (2 ^ 36 * g n ^ 4) := mul_le_mul a q (by positivity) (by positivity)
      _ = _ := by ring
  · have e : 5 * n ≤ k * (n - k) := by
      have a := Nat.mul_le_mul_right (n - k) (show 10 ≤ k by omega)
      omega
    have a : (n.choose k : ℝ) ≤ (2 : ℝ) ^ n := by
      exact_mod_cast Nat.choose_le_two_pow n k
    have q : (1 / 2 : ℝ) ^ (k * (n - k)) ≤ (1 / 2 : ℝ) ^ (5 * n) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) e
    have iden : (2 : ℝ) ^ n * g n = 1 := by
      unfold g
      rw [← mul_pow]
      norm_num
    unfold weight
    calc
      _ ≤ (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ (5 * n) := mul_le_mul a q (by positivity) (by positivity)
      _ = g n ^ 4 := by
        rw [Nat.mul_comm 5 n, pow_mul]
        change 2 ^ n * g n ^ 5 = _
        linear_combination g n ^ 4 * iden
      _ ≤ _ := by
        have : (1 : ℝ) ≤ (2 ^ 36 : ℝ) * n ^ 9 :=
            one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ nn)
        exact le_mul_of_one_le_left (by positivity) this

private lemma res_bounds {n} (hn : 10 ≤ n) :
    lead n * σ (n - 3) ≤ prob (res (n := n)) ∧ prob (res (n := n)) ≤ lead n + err n := by
  constructor
  · have h := prob_le (good_res (n := n) (by omega))
    rw [good_mass (by omega)] at h
    simpa [lead, div_eq_mul_inv] using h
  · apply (residual_bound (by omega)).trans
    have I : halfRange n 2 = insert 2 (insert 3 (halfRange n 4)) := by
      ext j
      simp [halfRange]
      omega
    rw [I, sum_insert (by simp [halfRange]), sum_insert (by simp [halfRange]), s2, s3]
    have each (k) (hk : k ∈ halfRange n 4) :
        2 * weight n k * σ k ≤ 2 * (2 ^ 36 * n ^ 9 * g n ^ 4) := by
      have a := (bounds (Strong : Tn k → Prop)).2
      change σ k ≤ 1 at a
      apply (mul_le_of_le_one_right (by unfold weight; positivity) a).trans
      gcongr
      exact tail_one hn hk
    have tail := sum_le_sum each
    simp only [sum_const, nsmul_eq_mul] at tail
    have cnt : ((halfRange n 4).card : ℝ) ≤ n := by
      exact_mod_cast (show (halfRange n 4).card ≤ n by simp [halfRange, Nat.card_Icc]; omega)
    have B := tail.trans (mul_le_mul_of_nonneg_right cnt (by have := g_pos n; positivity))
    unfold lead err
    have non := mul_nonneg (pow_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤
        n) 10) (pow_nonneg (g_pos n).le 4)
    nlinarith only [B, non]

private lemma lead_pos {n} (hn : 3 ≤ n) : 0 < lead n := by
  rw [exp3 n hn]
  have h := Nat.choose_pos hn
  have u := g_pos n
  positivity

private lemma lead_lower {n} (hn : 3 ≤ n) : g n ^ 3 ≤ lead n := by
  rw [exp3 n hn]
  have h : (1 : ℝ) ≤ n.choose 3 := by
    exact_mod_cast Nat.choose_pos hn
  exact le_mul_of_one_le_left (by have := g_pos n; positivity) (by linarith)

private lemma small_error : Tendsto (fun n ↦ err n / lead n) atTop (𝓝 0) := by
  apply squeeze_zero' _ (g := fun n : ℕ ↦ (2 ^ 38 : ℝ) * ((n : ℝ) ^ 10 * g n)) _
      (by simpa using (decay 10).const_mul (2 ^ 38 : ℝ))
  · filter_upwards [eventually_ge_atTop 3] with n hn
    unfold err
    have := lead_pos hn
    have := g_pos n
    positivity
  · filter_upwards [eventually_ge_atTop 3] with n hn
    apply (div_le_iff₀ (lead_pos hn)).mpr
    calc
      err n = 2 ^ 38 * ((n : ℝ) ^ 10 * g n) * g n ^ 3 := by unfold err; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (lead_lower hn) (by have := g_pos n; positivity)

private lemma lead_small : Tendsto lead atTop (𝓝 0) := by
  apply squeeze_zero' _ (g := fun n : ℕ ↦ 256 * ((n : ℝ) ^ 3 * g n)) _
      (by simpa using (decay 3).const_mul 256)
  · filter_upwards [eventually_ge_atTop 3] with n hn
    exact (lead_pos hn).le
  · filter_upwards [eventually_ge_atTop 3] with n hn
    rw [exp3 n hn, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply mul_le_mul (by exact_mod_cast Nat.choose_le_pow n 3) _ (pow_nonneg (g_pos n).le 3)
        (by positivity)
    simpa using pow_le_pow_of_le_one (g_pos n).le (g_le n) (by decide : 1 ≤ 3)

private lemma small_single : Tendsto singleScale atTop (𝓝 0) := by
  apply Tendsto.congr' _ (by simpa using (decay 1).const_mul 4 : Tendsto (fun n : ℕ ↦ 4 * ((n : ℝ) *
      g n)) atTop (𝓝 0))
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [exp1 _ hn]
  ring

private lemma strong_limit : Tendsto σ atTop (𝓝 1) := by
  have er : Tendsto err atTop (𝓝 0) := by
    have h := small_error.mul lead_small
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop 3] with n hn
    exact div_mul_cancel₀ _ (lead_pos hn).ne'
  have u := (small_single.add lead_small).add er
  norm_num at u
  have h : Tendsto (fun n ↦ prob (fails (n := n))) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun n ↦ (bounds _).1)) _ u
    filter_upwards [eventually_ge_atTop 10] with n hn
    rw [split_fails (by omega), single_exact _ (by omega)]
    have b := (res_bounds hn).2
    have g := g_pos n
    have N : (2 : ℝ) ≤ n := by
      exact_mod_cast (show 2 ≤ n by omega)
    have sub : 0 ≤ (n : ℝ) - 1 := by
      linarith
    nlinarith [show 0 ≤ 8 * (n : ℝ) * (n - 1) *
        RandomTournamentStrongConnectivity.g n ^ 2 by positivity]
  have e (n) : prob (fails (n := n)) = 1 - σ n := by
    change prob (fun T : Tn n ↦ ¬ tr n T) = _
    rw [prob_not, prob_congr (tr_iff (n := n)), σ]
  have z := (tendsto_const_nhds (x := (1 : ℝ))).sub h
  simpa only [e, sub_sub_cancel, sub_zero] using z

private lemma residual_limit : Tendsto (fun n ↦ prob (res (n := n)) / lead n) atTop (𝓝 1) := by
  have lo := strong_limit.comp (tendsto_sub_atTop_nat 3)
  have up := (tendsto_const_nhds (x := (1 : ℝ))).add small_error
  rw [add_zero] at up
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo up _ _ <;>
      filter_upwards [eventually_ge_atTop 10] with n hn
  · apply (le_div_iff₀ (lead_pos (by omega))).mpr
    rw [mul_comm]
    exact (res_bounds hn).1
  · apply (div_le_iff₀ (lead_pos (by omega))).mpr
    have p := (lead_pos (n := n) (by omega)).ne'
    simp only [add_mul, one_mul, div_mul_cancel₀ _ p]
    exact (res_bounds hn).2

/-- **The independent fair-pair law agrees with uniform counting.** Each increasing
pair contributes one independent coin; no diagonal or reverse-pair coin is sampled.

Source: Frieze–Karoński,
[§11.3](https://www.math.cmu.edu/~af1p/Book.pdf#page=267), for the model. -/
public theorem fair_probability {n} (P : Tournament (Fin n) → Prop) :
    (fairLaw {p : Fin n × Fin n // p.1 < p.2}).real {b | P (orientation b)} = probability n P := by
  classical
  let A := {p : Fin n × Fin n // p.1 < p.2} → Bool
  let s := (univ : Finset A).filter (fun b ↦ P (orientation b))
  have e : (s : Set A) = {b | P (orientation b)} := by
    ext x
    change x ∈ s ↔ P (orientation x)
    simp [s]
  rw [MathlibExt.Probability.Combinatorics.RandomSubset.fairLaw_eq_uniformOn, ← e,
    ← Finset.coe_univ (α := A), MeasureTheory.measureReal_def,
    ProbabilityTheory.uniformOn_apply_finset, univ_inter, ENNReal.toReal_div]
  simp only [ENNReal.toReal_natCast, card_univ]
  rw [probability_eq, prob_equiv orientation]
  rfl

/-- **Finite strong-connectivity recurrence.** The unique first strong component
has size $k$ with probability $\binom nk 2^{-k(n-k)}s_k$ for $1\le k\le n$, where $s_k$ is the
strong-connectivity probability on $k$ vertices. Subtracting every proper first
component gives the full strong probability at the next size.

Source: derived here for Frieze–Karoński
[Exercise 11.3.4](https://www.math.cmu.edu/~af1p/Book.pdf#page=267). -/
public theorem strong_recurrence (n : ℕ) :
    probability (n + 1) (fun T : Tournament (Fin (n + 1)) ↦ ¬ fails T) =
      1 - ∑ j ∈ range n, ((n + 1).choose (j + 1) : ℝ) * (1 / 2 : ℝ) ^ ((j + 1) * (n - j)) *
        probability (j + 1) (fun T : Tournament (Fin (j + 1)) ↦ ¬ fails T) := by
  have eq (m : ℕ) : probability m (fun T : Tn m ↦ ¬ fails T) = σ m :=
      (probability_eq _).trans <| prob_congr (fun T ↦ by
        change ¬ ¬ tr m T ↔ _; rw [not_not, tr_iff])
  simp_rw [eq]
  simpa [weight] using recurrence n

/-- **Failure with neither a source nor a sink.** Its leading probability is half
the number of triples times the probability that all cross arcs point in a specified direction.
The factor $1/2$ combines two directions with two cyclic orientations out of eight.

Source: the residual equivalent is derived here, not the qualitative statement
of Frieze–Karoński [Exercise 11.3.4](https://www.math.cmu.edu/~af1p/Book.pdf#page=267). -/
public theorem residual_equivalent :
    Tendsto (fun n : ℕ ↦ probability n (fun T : Tournament (Fin n) ↦ fails T ∧ ¬ endpoint T) /
      ((1 / 2 : ℝ) * n.choose 3 * (1 / 2 : ℝ) ^ (3 * (n - 3)))) atTop (𝓝 1) := by
  have e (n) : lead n = (1 / 2 : ℝ) * n.choose 3 * (1 / 2 : ℝ) ^ (3 * (n - 3)) := by
    unfold lead weight
    ring
  simp_rw [← e, probability_eq]
  exact residual_limit

private lemma lead_vs_single : Tendsto (fun n ↦ lead n / singleScale n) atTop (𝓝 0) := by
  apply squeeze_zero' _ (g := fun n : ℕ ↦ 256 * ((n : ℝ) ^ 3 * g n)) _
      (by simpa using (decay 3).const_mul 256)
  · filter_upwards [eventually_ge_atTop 3] with n hn
    have := lead_pos hn
    have := g_pos n
    rw [exp1 n (by omega)]
    positivity
  · filter_upwards [eventually_ge_atTop 3] with n hn
    rw [exp1 _ (by omega), exp3 _ hn]
    have pos := g_pos n
    have hn' : (1 : ℝ) ≤ n := by
      exact_mod_cast (show 1 ≤ n by omega)
    apply (div_le_iff₀ (by positivity)).mpr
    have c : (n.choose 3 : ℝ) ≤ (n : ℝ) ^ 3 := by
      exact_mod_cast Nat.choose_le_pow n 3
    have q : g n ^ 3 ≤ g n ^ 2 := pow_le_pow_of_le_one pos.le (g_le n) (by decide)
    calc
      _ ≤ 256 * (n : ℝ) ^ 3 * g n ^ 2 := mul_le_mul (by linarith) q (by positivity) (by positivity)
      _ ≤ _ := by
        nlinarith only [mul_nonneg (show 0 ≤ 4 * (n : ℝ) - 1 by linarith) (show 0 ≤ 256 *
               (n : ℝ) ^ 3 * g n ^ 2 by positivity)]

/-- **Leading disconnection probability.** A random tournament fails to be strongly
connected with probability asymptotic to $2n2^{-(n-1)}$. In particular the strong
probability tends to one.

Source: Frieze–Karoński [Exercise 11.3.4](https://www.math.cmu.edu/~af1p/Book.pdf#page=267)
for the qualitative assertion; the equivalent is derived here. -/
public theorem failure_equivalent :
    Tendsto (fun n : ℕ ↦ probability n fails / (2 * n * (1 / 2 : ℝ) ^ (n - 1)))
      atTop (𝓝 1) := by
  simp_rw [probability_eq]
  have lr := residual_limit.mul lead_vs_single
  norm_num at lr
  have sub : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) - 1) * g n) atTop (𝓝 0) := by
    apply squeeze_zero' _ (g := fun n : ℕ ↦ 2 * ((n : ℝ) * g n)) _
        (by simpa using (decay 1).const_mul 2)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have p := g_pos n
      have : (1 : ℝ) ≤ n := by
        exact_mod_cast hn
      positivity
    · filter_upwards with n
      have := g_pos n
      nlinarith
  have z := ((tendsto_const_nhds (x := (1 : ℝ))).sub sub).add lr
  norm_num at z
  apply z.congr'
  filter_upwards [eventually_ge_atTop 3] with n hn
  change 1 - 2 * ((n : ℝ) - 1) * g n + prob (res (n := n)) / lead n * (lead n / singleScale n) =
      prob (fails (n := n)) / singleScale n
  rw [split_fails (by omega), single_exact _ (by omega), exp1 _ (by omega)]
  have p := (g_pos n).ne'
  have a := (lead_pos hn).ne'
  have b : (n : ℝ) ≠ 0 := by
    exact_mod_cast (show n ≠ 0 by omega)
  field_simp
  ring

private lemma induced {n} (T : Tn n) (s : Finset (Fin n)) (h : Strong (restrictT T s)) :
    IsStronglyConnectedOn (fun i j ↦ T.edge i j = true) s := by
  intro i hi j hj
  have p := (strong_iff _).mp h ⟨i, hi⟩ ⟨j, hj⟩
  exact p.lift (p := fun x y ↦ x ∈ s ∧ y ∈ s ∧ T.edge x y = true) Subtype.val
    (fun x y e ↦ ⟨x.2, y.2, e⟩)

private def triangle {n} (T : Tn n) (s : Finset (Fin n)) :=
    ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, T.edge a b = true ∧ T.edge b c = true ∧ T.edge c a = true

private lemma cyclic {n} (T : Tn n) (s : Finset (Fin n)) (h : Strong (restrictT T s)) (sz : s.card =
    3) : triangle T s := by
  have succ (i : s) : ∃ j : s, T.edge i j = true := by
    by_contra! no
    have c : cut (rev (restrictT T s)) {i} := (cut_one ..).mpr (fun j ne ↦ by
      change T.edge _ _ = true
      rw [T.flip j i (Subtype.val_injective.ne ne)]
      simp [Bool.eq_false_iff.mpr (no j)])
    rcases (strong_rev _).mpr h _ c with e | e <;> have z :=
        congrArg Finset.card e <;> simp only [card_empty, card_singleton, card_univ,
        Fintype.card_coe, sz] at z <;> omega
  obtain ⟨a, b, c, ab, ac, bc, eq⟩ := card_eq_three.mp sz
  have step (u) (hu : u ∈ s) : T.edge u a = true ∨ T.edge u b = true ∨ T.edge u c = true := by
    obtain ⟨⟨v, q⟩, p⟩ := succ ⟨u, hu⟩
    change T.edge u v = true at p
    rw [eq] at q
    simp only [mem_insert, mem_singleton] at q
    rcases q with z | z | z <;> simp_all
  have A : a ∈ s := by
    simp [eq]
  have B : b ∈ s := by
    simp [eq]
  have C : c ∈ s := by
    simp [eq]
  have u := step a A
  have v := step b B
  have w := step c C
  have ab' := T.flip b a ab.symm
  have ac' := T.flip c a ac.symm
  have bc' := T.flip c b bc.symm
  simp only [T.loop, Bool.false_eq_true, false_or, or_false] at u v w
  by_cases x : T.edge a b = true
  · exact ⟨a, A, b, B, c, C, x, by grind, by grind⟩
  · exact ⟨a, A, c, C, b, B, by grind, by grind, by grind⟩

/-- **Two strongly connected blocks separated by a cyclic triple.** Three labels form a directed
cycle, all its arcs to the complement have the same direction, and the complementary induced
tournament is itself strongly connected. For $n=3$ the complement is empty and the last two
conditions hold trivially.

Source: the conditional structure is derived here for Frieze–Karoński
[Exercise 11.3.4](https://www.math.cmu.edu/~af1p/Book.pdf#page=267). -/
@[expose] public def cyclicEnd {n} (T : Tournament (Fin n)) :=
  ∃ s : Finset (Fin n), s.card = 3 ∧
    (∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, T.edge a b = true ∧ T.edge b c = true ∧ T.edge c a = true) ∧
    ((∀ i ∈ s, ∀ j ∉ s, T.edge i j = true) ∨ (∀ i ∈ s, ∀ j ∉ s, T.edge j i = true)) ∧
    IsStronglyConnectedOn (fun i j ↦ T.edge i j = true) sᶜ

private lemma good_end {n} (T : Tn n) : good T → cyclicEnd T := by
  rintro (⟨s, sz, h, b⟩|⟨s, sz, h, b⟩)
  · exact ⟨s, sz, cyclic _ _ h.2.2 sz, Or.inl h.2.1, induced _ _ ((strong_rev _).mp b.2.2)⟩
  · obtain ⟨a, ha, v, hv, w, hw, x, y, z⟩ := cyclic _ _ h.2.2 sz
    exact ⟨s, sz, ⟨w, hw, v, hv, a, ha, y, x, z⟩, Or.inr h.2.1, induced _ _ b.2.2⟩

/-- **Conditional cyclic-triple structure.** Among failures with no source or sink,
the conditional probability of a cyclic end with strongly connected remainder tends
to one. No independence between overlapping triple witnesses is assumed.

Source: derived here for the random tournament model of Frieze–Karoński,
[§11.3](https://www.math.cmu.edu/~af1p/Book.pdf#page=267). -/
public theorem conditional_cyclic_end :
    Tendsto (fun n : ℕ ↦
      probability n (fun T : Tournament (Fin n) ↦ (fails T ∧ ¬ endpoint T) ∧ cyclicEnd T) /
        probability n (fun T : Tournament (Fin n) ↦ fails T ∧ ¬ endpoint T)) atTop (𝓝 1) := by
  simp_rw [probability_eq]
  let J (n : ℕ) := prob (fun T : Tn n ↦ res T ∧ cyclicEnd T)
  have lo := strong_limit.comp (tendsto_sub_atTop_nat 3)
  have lim : Tendsto (fun n ↦ J n / lead n) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo residual_limit _ _ <;>
        filter_upwards [eventually_ge_atTop 10] with n hn
    · apply (le_div_iff₀ (lead_pos (by omega))).mpr
      have b := prob_le (fun T (h : good T) ↦ And.intro (good_res (n :=
          n) (by omega) T h) (good_end _ h))
      rw [good_mass (by omega)] at b
      simpa [J, lead, div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm] using b
    · apply div_le_div_of_nonneg_right (prob_le fun _ h ↦ h.1) (lead_pos (by omega)).le
  have rat := lim.div residual_limit (by norm_num)
  norm_num at rat
  apply rat.congr'
  filter_upwards [eventually_ge_atTop 3] with n hn
  exact div_div_div_cancel_right₀ (lead_pos hn).ne' _ _

/-- **Cut witness for failure.** A tournament fails strong connectivity exactly when
some nonempty proper set of labels beats its entire complement. The complement of
the set reachable from a vertex that cannot reach all others supplies such a cut.

Source: derived here for Frieze–Karoński
[§11.3](https://www.math.cmu.edu/~af1p/Book.pdf#page=267). -/
public theorem fails_iff_cut {n} (T : Tournament (Fin n)) : fails T ↔
    ∃ s : Finset (Fin n), s.Nonempty ∧ s ≠ univ ∧ ∀ i ∈ s, ∀ j ∉ s, T.edge i j = true := by
  change ¬ tr n T ↔ _
  rw [tr_iff]
  simp only [Strong, not_forall, not_or, ← nonempty_iff_ne_empty]
  unfold cut
  constructor <;> rintro ⟨s, a, b, c⟩ <;> first | exact ⟨s, b, c, a⟩ | exact ⟨s, c, a, b⟩

/-- **Turn event probabilities into counts.** The denominator is the size of the
whole orientation sample space, not the number of tournaments up to isomorphism.

Source: derived here from the fair-pair model of Frieze–Karoński,
[§11.3](https://www.math.cmu.edu/~af1p/Book.pdf#page=267). -/
public theorem event_count {n} (P : Tournament (Fin n) → Prop) [DecidablePred P] :
    ((univ.filter P).card : ℝ) = probability n P * Fintype.card (Tournament (Fin n)) := by
  rw [probability_eq, prob]
  rw [div_mul_cancel₀ _ (by exact_mod_cast (Fintype.card_pos (α := Tn n)).ne')]
  congr 2
  ext T
  simp

/-- **Endpoint event in arc notation.** The universal quantifiers exclude the diagonal.

Source: derived here for Frieze–Karoński
[§11.3](https://www.math.cmu.edu/~af1p/Book.pdf#page=267). -/
public theorem endpoint_iff {n} (T : Tournament (Fin n)) : endpoint T ↔
    (∃ i, ∀ j, j ≠ i → T.edge i j = true) ∨ ∃ i, ∀ j, j ≠ i → T.edge j i = true := by
  simp [endpoint, src, snk, cut_one, rev]

/-- **Partition of the sample space.** With at least two labels the three mutually
exclusive cases are an endpoint, a failure with no endpoint, and strong connectivity.

Source: derived here for Frieze–Karoński
[§11.3](https://www.math.cmu.edu/~af1p/Book.pdf#page=267). -/
public theorem three_cases {n} (hn : 2 ≤ n) :
    probability n endpoint +
      probability n (fun T : Tournament (Fin n) ↦ fails T ∧ ¬ endpoint T) +
      probability n (fun T : Tournament (Fin n) ↦ ¬ fails T) = 1 := by
  simp only [probability_eq]
  change prob (endpoint (n := n)) + prob (res (n := n)) + prob (fun T : Tn n ↦ ¬ fails T) = _
  rw [← split_fails hn, prob_not]
  ring

/-- **Second-order failure profile.** After removing the exact source-or-sink term
(including its intersection correction), the residual is asymptotic to the displayed
cyclic-triple contribution. The singleton overlap is not discarded at this scale.

Source: derived here for Frieze–Karoński
[Exercise 11.3.4](https://www.math.cmu.edu/~af1p/Book.pdf#page=267). -/
public theorem corrected_failure :
    Tendsto (fun n : ℕ ↦ (probability n fails -
      (2 * n * (1 / 2 : ℝ) ^ (n - 1) - n * (n - 1 : ℝ) * (1 / 2 : ℝ) ^ (2 * n - 3))) /
        ((1 / 2 : ℝ) * n.choose 3 * (1 / 2 : ℝ) ^ (3 * (n - 3)))) atTop (𝓝 1) := by
  apply residual_equivalent.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [← endpoint_probability hn]
  congr 1
  simp only [probability_eq]
  change prob (res (n := n)) = prob (fails (n := n)) - prob (endpoint (n := n))
  rw [split_fails hn]
  ring

/-- **The arc matrix uses the score-sequence convention.** On `Fin n` the bit matrix
of every sampled orientation satisfies the existing definition of a tournament.

Source: the [§11.3 fair orientation model](https://www.math.cmu.edu/~af1p/Book.pdf#page=267)
of Frieze–Karoński; the API identification is derived here. -/
public theorem isTournament {n} (T : Tournament (Fin n)) :
    MathlibExt.GraphTheory.TournamentScoreSequenceWanted.IsTournament T.edge := by
  refine ⟨T.loop, fun i j ne ↦ ?_⟩
  rw [T.flip j i ne.symm]
  cases T.edge i j <;> decide

/-- **Failure is reducibility of the existing Boolean tournament.** The score-sequence
API uses a losing cut; its complement is the winning cut in `fails_iff_cut`.

Source: derived here for Frieze–Karoński's
[§11.3 model](https://www.math.cmu.edu/~af1p/Book.pdf#page=267). -/
public theorem fails_iff_reducible {n} (T : Tournament (Fin n)) :
    fails T ↔ MathlibExt.GraphTheory.TournamentScoreSequenceWanted.IsReducible T.edge := by
  rw [fails_iff_cut]
  have sides (s : Finset (Fin n)) (a : s.Nonempty) (b : s ≠ univ) :
      (sᶜ : Finset (Fin n)).Nonempty ∧ sᶜ ≠ univ := by
    constructor
    · exact nonempty_iff_ne_empty.mpr (fun e ↦ b (by simpa using congrArg (·ᶜ) e))
    · intro e; obtain ⟨i, hi⟩ := a
      exact mem_compl.mp (show i ∈ sᶜ from e ▸ mem_univ i) hi
  constructor
  · rintro ⟨s, a, b, h⟩
    refine ⟨sᶜ, (sides s a b).1, (sides s a b).2, fun i hi j hj ↦ ?_⟩
    exact opposite T (h _ (by simpa using hj) _ (mem_compl.mp hi))
  · rintro ⟨s, a, b, h⟩
    refine ⟨sᶜ, (sides s a b).1, (sides s a b).2, fun i hi j hj ↦ ?_⟩
    have js : j ∈ s := by simpa using hj
    have ni := mem_compl.mp hi
    rw [T.flip i j (fun e ↦ ni (e ▸ js)), h _ js _ ni]
    rfl

/-- **Qualitative strong connectivity.** The probability that every label can
reach every other by a directed path tends to one.

Source: Frieze–Karoński, [Exercise 11.3.4](https://www.math.cmu.edu/~af1p/Book.pdf#page=267),
for the qualitative assertion. -/
public theorem strong_whp :
    Tendsto (fun n ↦ probability n (fun T : Tournament (Fin n) ↦ ¬ fails T)) atTop (𝓝 1) := by
  apply strong_limit.congr'
  exact Filter.Eventually.of_forall fun n ↦ (prob_congr (fun T ↦ by
    change Strong T ↔ ¬ ¬ tr n T
    rw [not_not, tr_iff])).trans (probability_eq _).symm

end MathlibExt.Combinatorics.RandomTournamentStrongConnectivity
