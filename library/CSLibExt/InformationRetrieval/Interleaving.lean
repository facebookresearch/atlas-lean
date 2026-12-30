/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.UniformOn
public import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Team-draft and balanced interleaving of two rankings

Is an interleaved comparison of two rankers fair to both? Here fair means only that both rankings
have the same probability to win. Two rankings $A$ and $B$ of documents are merged into one shown
list, and each method below computes from the user's clicks a credit of $A$ and a credit of $B$; a
ranking wins when its credit is strictly larger. In team-draft interleaving the team with fewer
picks picks next, a fair coin decides each tie, and the picking ranking appends its highest-ranked
document not yet shown; a click credits the team that placed the document. In balanced interleaving
the ranking whose pointer is behind adds its next document unless it is already shown, a coin
decides when the pointers are equal, and the merging stops when one pointer reaches the end of its
ranking; the credit of a ranking is the number of clicks on its top $k$ documents, where $k$ is the
better rank of the lowest clicked document, so one click can credit both rankings. For two rankings
of the same documents without repetition, independent fair coins for the rounds and clicks
independent of these coins, team-draft interleaving gives both rankings the same probability to win
and the same expected credit. Balanced interleaving of $(0, 1, 2)$ and $(1, 2, 0)$ with a fair coin
and one click at a position independent of the coin gives the second ranking probability
$1/2 + q_3/2$ to win, where $q_3$ is the probability of a click at the third position.

* `teamDraftStep`, `teamDraft`, `teamCredit`: team-draft interleaving of two rankings for given
  coins, and the credit of a team for a set of clicked positions.
* `balancedAux`, `balanced`, `balancedCredits`: balanced interleaving of two rankings for a given
  coin, and the credits of the two rankings for a set of clicked positions.
* `measureReal_teamDraft_win_eq`: for two rankings of the same documents without repetition,
  independent fair coins for the first $|A|$ rounds and clicks independent of them, team-draft
  interleaving gives both rankings the same probability to win.
* `integral_teamCredit_eq`: under the same hypotheses, both teams have the same expected credit.
* `balanced_example`: balanced interleaving of $(0, 1, 2)$ and $(1, 2, 0)$, with a fair coin and one
  click at a position $J$ independent of it, makes $(0, 1, 2)$ win with probability
  $(P(J = 0) + P(J = 1))/2$ and $(1, 2, 0)$ win with probability $1/2 + P(J = 2)/2$.

**Reading.** For two rankings of the same documents without repetition, independent fair coins for
the rounds and clicks independent of these coins, team-draft interleaving is fair in the sense
above. In the balanced
example, a user who clicks the third position with positive probability gives $(1, 2, 0)$ the higher
probability to win, although the two rankings hold the same documents; a user who clicks one of the
three positions uniformly at random makes it win with probability $2/3$.

## References

* T. Joachims, *Optimizing search engines using clickthrough data*, Proceedings of the 8th ACM
  SIGKDD International Conference on Knowledge Discovery and Data Mining (KDD), 2002.
* F. Radlinski, M. Kurup and T. Joachims, *How does clickthrough data reflect retrieval quality?*,
  Proceedings of the 17th ACM Conference on Information and Knowledge Management (CIKM), 2008.
* K. Hofmann, S. Whiteson and M. de Rijke, *A probabilistic method for inferring preferences from
  clicks*, Proceedings of the 20th ACM Conference on Information and Knowledge Management (CIKM),
  2011.
-/

@[expose] public section

namespace Cslib.InformationRetrieval.Interleaving

open MeasureTheory ProbabilityTheory Finset

variable {D : Type*} [DecidableEq D]

/-- **One step of team-draft interleaving.** For two rankings $A$ and $B$, given as lists of
documents, coins $c_0, c_1, \dots$ and the list $L$ of shown documents with their team labels,
`true` for $A$ and `false` for $B$: if both rankings still have a document not shown, the team with
fewer picks so far picks, and when both teams have $r$ picks the coin $c_r$ decides, `true` letting
$A$ pick. The picking team appends its highest-ranked document not yet shown, labelled with its
team. When every document of one ranking is shown, the list does not change.

Source: the team-draft rule of F. Radlinski, M. Kurup and T. Joachims, *How does clickthrough data
reflect retrieval quality?*, Proceedings of the 17th ACM Conference on Information and Knowledge
Management (CIKM), 2008; written here as one step. -/
def teamDraftStep (A B : List D) (c : ℕ → Bool) (L : List (D × Bool)) : List (D × Bool) :=
  match A.find? (· ∉ L.map Prod.fst), B.find? (· ∉ L.map Prod.fst) with
  | some a, some b =>
    if L.countP (·.2) < L.countP (!·.2) ∨ (L.countP (·.2) = L.countP (!·.2) ∧ c (L.countP (·.2)))
    then L ++ [(a, true)] else L ++ [(b, false)]
  | _, _ => L

/-- **Team-draft interleaving.** For two rankings $A$ and $B$ and coins $c_0, c_1, \dots$, the shown
list with team labels obtained by $|A| + |B|$ steps of team-draft interleaving from the empty list;
every step that changes the list shows a new document, so the list is complete after these steps.

Source: F. Radlinski, M. Kurup and T. Joachims, *How does clickthrough data reflect retrieval
quality?*, Proceedings of the 17th ACM Conference on Information and Knowledge Management (CIKM),
2008; written here as notation. -/
def teamDraft (A B : List D) (c : ℕ → Bool) : List (D × Bool) :=
  (teamDraftStep A B c)^[A.length + B.length] []

/-- **Credit of a team.** For a shown list $L$ with team labels, a set $K$ of clicked positions,
counted from $0$, and a team, the number of clicked positions whose document carries the label of
that team.

Source: the credit rule of F. Radlinski, M. Kurup and T. Joachims, *How does clickthrough data
reflect retrieval quality?*, Proceedings of the 17th ACM Conference on Information and Knowledge
Management (CIKM), 2008; written here as notation. -/
def teamCredit (L : List (D × Bool)) (K : Finset ℕ) (team : Bool) : ℕ :=
  #{j ∈ K | (L[j]?).map Prod.snd = some team}

/-- **Balanced interleaving, with pointers.** For two rankings $A$ and $B$, a coin `aFirst`, a
number of steps left, two pointers $k_a$ and $k_b$ and the shown list $L$: while steps are left and
both pointers are inside their rankings, the ranking whose pointer is behind, or $A$ when the
pointers are equal and the coin is $\mathsf{true}$, adds its document at its pointer unless that
document is already shown, and advances its pointer. The value is the shown list when no step is
left, even if both pointers are inside their rankings, or when one pointer reaches the end of its
ranking.

Source: the balanced interleaving of T. Joachims, *Optimizing search engines using clickthrough
data*, Proceedings of the 8th ACM SIGKDD International Conference on Knowledge Discovery and Data
Mining (KDD), 2002; written here as notation. -/
def balancedAux (A B : List D) (aFirst : Bool) : ℕ → ℕ → ℕ → List D → List D
  | 0, _, _, L => L
  | fuel + 1, ka, kb, L =>
    if h : ka < A.length ∧ kb < B.length then
      if ka < kb ∨ (ka = kb ∧ aFirst) then
        balancedAux A B aFirst fuel (ka + 1) kb (if A[ka] ∈ L then L else L ++ [A[ka]])
      else
        balancedAux A B aFirst fuel ka (kb + 1) (if B[kb] ∈ L then L else L ++ [B[kb]])
    else L

/-- **Balanced interleaving.** For two rankings $A$ and $B$ and a coin `aFirst`, the shown list
obtained from the empty list with both pointers at $0$ and $|A| + |B|$ steps.

Source: T. Joachims, *Optimizing search engines using clickthrough data*, Proceedings of the 8th ACM
SIGKDD International Conference on Knowledge Discovery and Data Mining (KDD), 2002; written here as
notation. -/
def balanced (A B : List D) (aFirst : Bool) : List D :=
  balancedAux A B aFirst (A.length + B.length) 0 0 []

/-- **Credits of balanced interleaving.** For two rankings $A$ and $B$, a shown list $L$ and a set
$K$ of clicked positions, counted from $0$: with no click, or when the largest clicked position is
outside $L$, both credits are $0$; otherwise, with $d$ the document at the largest clicked position
and $k$ the smaller of the ranks of $d$ in $A$ and in $B$ plus one, ranks counted from $0$ and a
document absent from a ranking having the length of that ranking as its rank, the credit of each
ranking is the number of clicked positions whose document is among its first $k$ documents.

Source: the credit rule of T. Joachims, *Optimizing search engines using clickthrough data*,
Proceedings of the 8th ACM SIGKDD International Conference on Knowledge Discovery and Data Mining
(KDD), 2002; written here as notation. -/
def balancedCredits (A B L : List D) (K : Finset ℕ) : ℕ × ℕ :=
  if h : K.Nonempty then
    match L[K.max' h]? with
    | some d =>
      (#{j ∈ K | ∃ x ∈ L[j]?, x ∈ A.take (min (A.idxOf d) (B.idxOf d) + 1)},
        #{j ∈ K | ∃ x ∈ L[j]?, x ∈ B.take (min (A.idxOf d) (B.idxOf d) + 1)})
    | none => (0, 0)
  else (0, 0)

section Proofs

-- the label of position `j` under the coins `c`: the coin of round `j / 2`, negated at odd `j`
private def lab (c : ℕ → Bool) (j : ℕ) : Bool := if j % 2 = 0 then c (j / 2) else !c (j / 2)

private lemma lab_even (c : ℕ → Bool) (r : ℕ) : lab c (2 * r) = c r := by
  have h1 : 2 * r % 2 = 0 := by omega
  have h2 : 2 * r / 2 = r := by omega
  simp [lab, h1, h2]

private lemma lab_odd (c : ℕ → Bool) (r : ℕ) : lab c (2 * r + 1) = !c r := by
  have h1 : (2 * r + 1) % 2 = 1 := by omega
  have h2 : (2 * r + 1) / 2 = r := by omega
  simp [lab, h1, h2]

-- after `2 r` positions each team holds `r` of them
private lemma count_lab_even (c : ℕ → Bool) (r : ℕ) :
    ((List.range (2 * r)).map (lab c)).count true = r ∧
      ((List.range (2 * r)).map (lab c)).count false = r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show 2 * (r + 1) = 2 * r + 1 + 1 by ring, List.range_succ, List.range_succ]
    simp only [List.map_append, List.map_cons, List.map_nil, List.count_append, lab_even,
      lab_odd, ih.1, ih.2]
    cases c r <;> simp

-- the label of the next position is the decision of the team-draft step
private lemma decide_eq_lab (c : ℕ → Bool) (s : ℕ) :
    decide (((List.range s).map (lab c)).count true < ((List.range s).map (lab c)).count false ∨
      (((List.range s).map (lab c)).count true = ((List.range s).map (lab c)).count false ∧
        c (((List.range s).map (lab c)).count true) = true)) = lab c s := by
  obtain ⟨r, rfl | rfl⟩ := Nat.even_or_odd' s
  · rw [(count_lab_even c r).1, (count_lab_even c r).2, lab_even]
    simp
  · rw [List.range_succ, List.map_append, List.count_append, List.count_append,
      (count_lab_even c r).1, (count_lab_even c r).2, lab_odd]
    simp only [List.map_cons, List.map_nil, lab_even]
    cases c r <;> simp

variable {A B : List D}

-- a list shorter than a list `A` of distinct documents misses a document of `A`
omit [DecidableEq D] in
private lemma exists_notMem (hA : A.Nodup) {S : List D} (hlt : S.length < A.length) :
    ∃ a ∈ A, a ∉ S := by
  by_contra h
  simp only [not_exists, not_and, not_not] at h
  have := hA.length_le_of_subset fun a ha => h a ha
  omega

-- a list of distinct documents of `A` as long as `A` holds all of them
omit [DecidableEq D] in
private lemma mem_of_length_le {S : List D} (hS : S.Nodup) (hSA : ∀ x ∈ S, x ∈ A)
    (hlen : A.length ≤ S.length) : ∀ a ∈ A, a ∈ S := by
  intro a ha
  by_contra hna
  have hsub : a :: S ⊆ A := by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ha
    · exact hSA x hx
  have h := (List.nodup_cons.2 ⟨hna, hS⟩).length_le_of_subset hsub
  simp only [List.length_cons] at h
  omega

-- one team-draft step before all documents are shown
private lemma step_spec (hA : A.Nodup) (hAB : A.Perm B) (c : ℕ → Bool) (L : List (D × Bool))
    (hlt : L.length < A.length) :
    ∃ d, d ∉ L.map Prod.fst ∧ d ∈ A ∧ teamDraftStep A B c L = L ++ [(d,
      decide (L.countP (·.2) < L.countP (!·.2) ∨
        (L.countP (·.2) = L.countP (!·.2) ∧ c (L.countP (·.2)) = true)))] := by
  obtain ⟨a, haA, haS⟩ := exists_notMem hA (S := L.map Prod.fst) (by simpa using hlt)
  have hfa : ∃ a', A.find? (· ∉ L.map Prod.fst) = some a' := by
    cases h : A.find? (· ∉ L.map Prod.fst) with
    | none => exact absurd ((List.find?_eq_none.1 h) a haA) (by simpa using haS)
    | some a' => exact ⟨a', rfl⟩
  have hfb : ∃ b', B.find? (· ∉ L.map Prod.fst) = some b' := by
    cases h : B.find? (· ∉ L.map Prod.fst) with
    | none => exact absurd ((List.find?_eq_none.1 h) a (hAB.mem_iff.1 haA)) (by simpa using haS)
    | some b' => exact ⟨b', rfl⟩
  obtain ⟨a', ha'⟩ := hfa
  obtain ⟨b', hb'⟩ := hfb
  have ha'S : a' ∉ L.map Prod.fst := by simpa using List.find?_some ha'
  have hb'S : b' ∉ L.map Prod.fst := by simpa using List.find?_some hb'
  have ha'A : a' ∈ A := List.mem_of_find?_eq_some ha'
  have hb'A : b' ∈ A := hAB.mem_iff.2 (List.mem_of_find?_eq_some hb')
  by_cases hcond : L.countP (·.2) < L.countP (!·.2) ∨
      (L.countP (·.2) = L.countP (!·.2) ∧ c (L.countP (·.2)) = true)
  · refine ⟨a', ha'S, ha'A, ?_⟩
    simp only [teamDraftStep, ha', hb']
    simp [hcond]
  · refine ⟨b', hb'S, hb'A, ?_⟩
    simp only [teamDraftStep, ha', hb']
    simp [hcond]

-- the first `s ≤ |A|` steps show `s` distinct documents of `A` with the labels `lab c`
private lemma iterate_spec (hA : A.Nodup) (hAB : A.Perm B) (c : ℕ → Bool) :
    ∀ s ≤ A.length, ((teamDraftStep A B c)^[s] []).length = s ∧
      (((teamDraftStep A B c)^[s] []).map Prod.fst).Nodup ∧
      (∀ x ∈ ((teamDraftStep A B c)^[s] []).map Prod.fst, x ∈ A) ∧
      ((teamDraftStep A B c)^[s] []).map Prod.snd = (List.range s).map (lab c) := by
  intro s
  induction s with
  | zero => intro _; simp
  | succ s ih =>
    intro hs
    obtain ⟨hlen, hnd, hsub, hlab⟩ := ih (by omega)
    set L := (teamDraftStep A B c)^[s] [] with hL
    obtain ⟨d, hdS, hdA, hstep⟩ := step_spec hA hAB c L (by omega)
    have hcA : L.countP (·.2) = ((List.range s).map (lab c)).count true := by
      rw [← hlab, List.count_eq_countP, List.countP_map]
      refine List.countP_congr fun x _ => ?_
      rcases x with ⟨_, _ | _⟩ <;> simp
    have hcB : L.countP (!·.2) = ((List.range s).map (lab c)).count false := by
      rw [← hlab, List.count_eq_countP, List.countP_map]
      refine List.countP_congr fun x _ => ?_
      rcases x with ⟨_, _ | _⟩ <;> simp
    rw [Function.iterate_succ_apply', ← hL, hstep]
    refine ⟨by simp [hlen], ?_, ?_, ?_⟩
    · rw [List.map_append, List.map_cons, List.map_nil, List.nodup_append]
      refine ⟨hnd, List.nodup_singleton _, ?_⟩
      intro x hx y hy
      rw [List.mem_singleton] at hy
      rintro rfl
      rw [hy] at hx
      exact hdS hx
    · intro x hx
      rw [List.map_append, List.mem_append] at hx
      rcases hx with hx | hx
      · exact hsub x hx
      · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hx
        exact hx ▸ hdA
    · rw [List.map_append, hlab, List.range_succ, List.map_append, hcA, hcB]
      simp only [List.map_cons, List.map_nil, decide_eq_lab]

-- the labels of team-draft interleaving
private lemma teamDraft_labels (hA : A.Nodup) (hAB : A.Perm B) (c : ℕ → Bool) :
    (teamDraft A B c).map Prod.snd = (List.range A.length).map (lab c) := by
  obtain ⟨hlen, hnd, hsub, hlab⟩ := iterate_spec hA hAB c A.length le_rfl
  have hfix : teamDraftStep A B c ((teamDraftStep A B c)^[A.length] []) =
      (teamDraftStep A B c)^[A.length] [] := by
    have hall := mem_of_length_le hnd hsub (by simp [hlen])
    have hnone : A.find? (· ∉ ((teamDraftStep A B c)^[A.length] []).map Prod.fst) = none :=
      List.find?_eq_none.2 fun x hx => by
        simp only [decide_eq_true_eq, not_not]
        exact hall x hx
    simp only [teamDraftStep, hnone]
  have hBl : B.length = A.length := hAB.length_eq.symm
  rw [teamDraft, hBl, Function.iterate_add_apply, Function.iterate_fixed hfix, hlab]

end Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

section Proofs

-- the coins of the first `m` rounds, extended by `false`
private def extend {m : ℕ} (c : Fin m → Bool) (r : ℕ) : Bool :=
  if h : r < m then c ⟨r, h⟩ else false

-- the credit of a team as a function of the first `m` coins and of the clicked positions
private def credit (m : ℕ) (c : Fin m → Bool) (K : Finset ℕ) (team : Bool) : ℕ :=
  #{j ∈ K | ((List.range m).map (lab (extend c)))[j]? = some team}

omit [MeasurableSpace Ω] in
private lemma teamCredit_eq {A B : List D} (hA : A.Nodup) (hAB : A.Perm B) (c : ℕ → Bool)
    (K : Finset ℕ) (team : Bool) :
    teamCredit (teamDraft A B c) K team = credit A.length (fun r => c r) K team := by
  have hl : (List.range A.length).map (lab c) =
      (List.range A.length).map (lab (extend fun r : Fin A.length => c r)) := by
    refine List.map_congr_left fun j hj => ?_
    have hj' : j / 2 < A.length := lt_of_le_of_lt (Nat.div_le_self _ _) (List.mem_range.1 hj)
    simp [lab, extend, hj']
  simp only [teamCredit, credit, ← List.getElem?_map, teamDraft_labels hA hAB, hl]

omit [MeasurableSpace Ω] in
-- negating every coin negates every label
private lemma credit_not (m : ℕ) (c : Fin m → Bool) (K : Finset ℕ) (team : Bool) :
    credit m (fun r => !c r) K team = credit m c K (!team) := by
  have hl : (List.range m).map (lab (extend fun r => !c r)) =
      ((List.range m).map (lab (extend c))).map not := by
    rw [List.map_map]
    refine List.map_congr_left fun j hj => ?_
    have hj' : j / 2 < m := lt_of_le_of_lt (Nat.div_le_self _ _) (List.mem_range.1 hj)
    simp only [Function.comp_apply, lab, extend, hj', ↓reduceDIte]
    split_ifs <;> simp
  unfold credit
  rw [hl]
  congr 1
  ext j
  simp only [mem_filter, List.getElem?_map]
  constructor
  · rintro ⟨hj, h⟩
    refine ⟨hj, ?_⟩
    cases h' : ((List.range m).map (lab (extend c)))[j]? <;> simp_all
  · rintro ⟨hj, h⟩
    refine ⟨hj, ?_⟩
    rw [h]
    simp

omit [MeasurableSpace Ω] in
-- negating every coin preserves the uniform law of the coins
private lemma measurePreserving_not (m : ℕ) :
    MeasurePreserving (fun (c : Fin m → Bool) r => !c r) (uniformOn Set.univ)
      (uniformOn Set.univ) := by
  refine ⟨measurable_of_countable _, Measure.ext_of_singleton fun x => ?_⟩
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton x), uniformOn_univ,
    uniformOn_univ]
  congr 1
  have h : (fun (c : Fin m → Bool) r => !c r) ⁻¹' {x} = {fun r => !x r} := by
    ext c
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro rfl
      funext r
      simp
    · rintro rfl
      funext r
      simp
  rw [h, Measure.count_singleton, Measure.count_singleton]

omit [MeasurableSpace Ω] in
-- negating every coin, keeping the clicks
private def notEquiv (m : ℕ) : ((Fin m → Bool) × Finset ℕ) ≃ᵐ ((Fin m → Bool) × Finset ℕ) where
  toFun p := (fun r => !p.1 r, p.2)
  invFun p := (fun r => !p.1 r, p.2)
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun := measurable_of_countable _
  measurable_invFun := measurable_of_countable _

-- the joint law of the coins and of the clicks is preserved by negating every coin
private lemma measurePreserving_notEquiv {m : ℕ} {Cr : Ω → Fin m → Bool} {K : Ω → Finset ℕ}
    (hC : HasLaw Cr (uniformOn Set.univ) P) (hK : AEMeasurable K P) (hCK : IndepFun Cr K P) :
    MeasurePreserving (notEquiv m) (P.map fun ω => (Cr ω, K ω))
      (P.map fun ω => (Cr ω, K ω)) := by
  rw [(indepFun_iff_map_prod_eq_prod_map_map hC.aemeasurable hK).1 hCK]
  have hneg : MeasurePreserving (fun (c : Fin m → Bool) r => !c r) (P.map Cr) (P.map Cr) := by
    rw [hC.map_eq]
    exact measurePreserving_not m
  exact hneg.prod (MeasurePreserving.id _)

end Proofs

/-- **For two rankings of the same documents without repetition, independent fair coins for the
first $|A|$ rounds and clicks independent of these coins, team-draft interleaving gives both
rankings the same probability to win.** Let $A$ be a list of documents without repetition and $B$ a
reordering of $A$, let $C$ be random coins whose first $|A|$ values are uniform on $\{0, 1\}^{|A|}$,
so independent and fair, and let $K$ be a random set of clicked positions, with any law, independent
of these coins. Then the probability that the credit of $A$ is larger than the credit of $B$ equals
the probability that the credit of $B$ is larger than the credit of $A$.

Source: team-draft interleaving is that of F. Radlinski, M. Kurup and T. Joachims, *How does
clickthrough data reflect retrieval quality?*, Proceedings of the 17th ACM Conference on Information
and Knowledge Management (CIKM), 2008. Derived here: this statement and its proof. -/
theorem measureReal_teamDraft_win_eq {A B : List D} (hA : A.Nodup) (hAB : A.Perm B)
    {C : Ω → ℕ → Bool} {K : Ω → Finset ℕ}
    (hC : HasLaw (fun ω (r : Fin A.length) => C ω r) (uniformOn Set.univ) P)
    (hK : AEMeasurable K P) (hCK : IndepFun (fun ω (r : Fin A.length) => C ω r) K P) :
    P.real {ω | teamCredit (teamDraft A B (C ω)) (K ω) false <
        teamCredit (teamDraft A B (C ω)) (K ω) true} =
      P.real {ω | teamCredit (teamDraft A B (C ω)) (K ω) true <
        teamCredit (teamDraft A B (C ω)) (K ω) false} := by
  simp_rw [teamCredit_eq hA hAB]
  set Cr : Ω → Fin A.length → Bool := fun ω r => C ω r
  have hpair : AEMeasurable (fun ω => (Cr ω, K ω)) P := hC.aemeasurable.prodMk hK
  have hg := measurePreserving_notEquiv hC hK hCK
  set S : Set ((Fin A.length → Bool) × Finset ℕ) :=
    {p | credit A.length p.1 p.2 false < credit A.length p.1 p.2 true}
  set S' : Set ((Fin A.length → Bool) × Finset ℕ) :=
    {p | credit A.length p.1 p.2 true < credit A.length p.1 p.2 false}
  have hS : MeasurableSet S := (Set.to_countable S).measurableSet
  have hS' : MeasurableSet S' := (Set.to_countable S').measurableSet
  have hpre : notEquiv A.length ⁻¹' S = S' := by
    ext p
    simp only [S, S', Set.mem_preimage, Set.mem_ofPred_eq]
    change credit A.length (fun r => !p.1 r) p.2 false <
      credit A.length (fun r => !p.1 r) p.2 true ↔ _
    rw [credit_not, credit_not, Bool.not_false, Bool.not_true]
  have h1 : P.real {ω | credit A.length (Cr ω) (K ω) false < credit A.length (Cr ω) (K ω) true} =
      (P.map fun ω => (Cr ω, K ω)).real S := by
    rw [measureReal_def, measureReal_def, Measure.map_apply_of_aemeasurable hpair hS]
    rfl
  have h2 : P.real {ω | credit A.length (Cr ω) (K ω) true < credit A.length (Cr ω) (K ω) false} =
      (P.map fun ω => (Cr ω, K ω)).real S' := by
    rw [measureReal_def, measureReal_def, Measure.map_apply_of_aemeasurable hpair hS']
    rfl
  rw [h1, h2, ← hpre, measureReal_def, measureReal_def, hg.measure_preimage hS.nullMeasurableSet]

/-- **For two rankings of the same documents without repetition, independent fair coins for the
first $|A|$ rounds and clicks independent of these coins, both teams of team-draft interleaving have
the same expected credit.** Let $A$ be a list of documents without repetition and $B$ a reordering
of $A$, let $C$ be random coins whose first $|A|$ values are uniform on $\{0, 1\}^{|A|}$, so
independent and fair, and let $K$ be a random set of clicked positions, with any law, independent of
these coins. Then the mean
over all outcomes of the credit of $A$ equals that of the credit of $B$.

Source: team-draft interleaving is that of F. Radlinski, M. Kurup and T. Joachims, *How does
clickthrough data reflect retrieval quality?*, Proceedings of the 17th ACM Conference on Information
and Knowledge Management (CIKM), 2008. Derived here: this statement and its proof. -/
theorem integral_teamCredit_eq {A B : List D} (hA : A.Nodup) (hAB : A.Perm B)
    {C : Ω → ℕ → Bool} {K : Ω → Finset ℕ}
    (hC : HasLaw (fun ω (r : Fin A.length) => C ω r) (uniformOn Set.univ) P)
    (hK : AEMeasurable K P) (hCK : IndepFun (fun ω (r : Fin A.length) => C ω r) K P) :
    ∫ ω, (teamCredit (teamDraft A B (C ω)) (K ω) true : ℝ) ∂P =
      ∫ ω, (teamCredit (teamDraft A B (C ω)) (K ω) false : ℝ) ∂P := by
  simp_rw [teamCredit_eq hA hAB]
  set Cr : Ω → Fin A.length → Bool := fun ω r => C ω r
  have hpair : AEMeasurable (fun ω => (Cr ω, K ω)) P := hC.aemeasurable.prodMk hK
  have hg := measurePreserving_notEquiv hC hK hCK
  have h (team : Bool) : ∫ ω, (credit A.length (Cr ω) (K ω) team : ℝ) ∂P =
      ∫ p, (credit A.length p.1 p.2 team : ℝ) ∂(P.map fun ω => (Cr ω, K ω)) :=
    (integral_map hpair (f := fun p => (credit A.length p.1 p.2 team : ℝ))
      (measurable_of_countable _).aestronglyMeasurable).symm
  rw [h, h, ← hg.integral_comp' (fun p => (credit A.length p.1 p.2 false : ℝ))]
  congr 1
  funext p
  change (credit A.length p.1 p.2 true : ℝ) = credit A.length (fun r => !p.1 r) p.2 false
  rw [credit_not, Bool.not_false]

section Proofs

-- the probability of an event on a fair coin and an independent position, as a finite sum
private lemma measureReal_coin_position {X : Ω → Bool} {J : Ω → Fin 3}
    (hX : HasLaw X (uniformOn Set.univ) P) (hJ : AEMeasurable J P) (hXJ : IndepFun X J P)
    (f : Bool → Fin 3 → Prop) [DecidablePred fun p : Bool × Fin 3 => f p.1 p.2] :
    P.real {ω | f (X ω) (J ω)} =
      ∑ p ∈ univ.filter (fun p : Bool × Fin 3 => f p.1 p.2), P.real {ω | J ω = p.2} / 2 := by
  have hpair : AEMeasurable (fun ω => (X ω, J ω)) P := hX.aemeasurable.prodMk hJ
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hJ).1 hXJ
  have hset : {ω | f (X ω) (J ω)} = (fun ω => (X ω, J ω)) ⁻¹'
      ↑(univ.filter (fun p : Bool × Fin 3 => f p.1 p.2)) := by
    ext ω
    simp
  rw [hset, measureReal_def, ← Measure.map_apply_of_aemeasurable hpair
    (Set.to_countable _).measurableSet, ← measureReal_def, ← sum_measureReal_singleton, hmap]
  refine sum_congr rfl fun p _ => ?_
  rw [← Set.singleton_prod_singleton, measureReal_prod_prod, hX.map_eq, measureReal_def,
    uniformOn_univ, Measure.count_singleton, measureReal_def,
    Measure.map_apply_of_aemeasurable hJ (measurableSet_singleton _)]
  simp only [Fintype.card_bool, Nat.cast_ofNat, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_ofNat, Set.preimage, Set.mem_singleton_iff]
  rw [measureReal_def]
  ring

end Proofs

/-- **Balanced interleaving of the rankings $(0, 1, 2)$ and $(1, 2, 0)$, with a fair coin and one
click at a position $J$ independent of the coin, makes $(0, 1, 2)$ win with probability
$(P(J = 0) + P(J = 1))/2$ and $(1, 2, 0)$ win with probability $1/2 + P(J = 2)/2$.** Let $X$ be a
fair coin and $J$ a random position among $0, 1, 2$, independent of $X$. Then, for the shown list of
balanced interleaving with the coin $X$ and the single click at $J$, the first ranking has the
larger credit with probability $(P(J = 0) + P(J = 1))/2$ and the second with probability
$1/2 + P(J = 2)/2$.

Source: the bias of balanced interleaving under clicks that do not depend on the documents is
discussed by K. Hofmann, S. Whiteson and M. de Rijke, *A probabilistic method for inferring
preferences from clicks*, Proceedings of the 20th ACM Conference on Information and Knowledge
Management (CIKM), 2011, in substance. Derived here: this example, its probabilities and the proof.
-/
theorem balanced_example {X : Ω → Bool} {J : Ω → Fin 3}
    (hX : HasLaw X (uniformOn Set.univ) P) (hJ : AEMeasurable J P) (hXJ : IndepFun X J P) :
    P.real {ω | (balancedCredits [0, 1, 2] [1, 2, 0] (balanced [0, 1, 2] [1, 2, 0] (X ω))
        {(J ω : ℕ)}).2 < (balancedCredits [0, 1, 2] [1, 2, 0]
        (balanced [0, 1, 2] [1, 2, 0] (X ω)) {(J ω : ℕ)}).1} =
        (P.real {ω | J ω = 0} + P.real {ω | J ω = 1}) / 2 ∧
      P.real {ω | (balancedCredits [0, 1, 2] [1, 2, 0] (balanced [0, 1, 2] [1, 2, 0] (X ω))
        {(J ω : ℕ)}).1 < (balancedCredits [0, 1, 2] [1, 2, 0]
        (balanced [0, 1, 2] [1, 2, 0] (X ω)) {(J ω : ℕ)}).2} =
        1 / 2 + P.real {ω | J ω = 2} / 2 := by
  have hsum : P.real {ω | J ω = 0} + P.real {ω | J ω = 1} + P.real {ω | J ω = 2} = 1 := by
    have h := sum_measureReal_singleton (μ := P.map J) (univ : Finset (Fin 3))
    have h1 : (P.map J).real Set.univ = 1 := by simp [measureReal_def]
    rw [Finset.coe_univ, h1, Fin.sum_univ_three] at h
    simp only [measureReal_def, Measure.map_apply_of_aemeasurable hJ (measurableSet_singleton _)]
      at h
    exact h
  constructor
  · refine (measureReal_coin_position hX hJ hXJ
      (fun x j => (balancedCredits [0, 1, 2] [1, 2, 0] (balanced [0, 1, 2] [1, 2, 0] x)
        {(j : ℕ)}).2 < (balancedCredits [0, 1, 2] [1, 2, 0] (balanced [0, 1, 2] [1, 2, 0] x)
        {(j : ℕ)}).1)).trans ?_
    have : (univ.filter fun p : Bool × Fin 3 => (balancedCredits [0, 1, 2] [1, 2, 0]
        (balanced [0, 1, 2] [1, 2, 0] p.1) {(p.2 : ℕ)}).2 < (balancedCredits [0, 1, 2]
        [1, 2, 0] (balanced [0, 1, 2] [1, 2, 0] p.1) {(p.2 : ℕ)}).1) = {(true, 0), (false, 1)} := by
      decide
    rw [this, sum_pair (by decide)]
    ring
  · refine (measureReal_coin_position hX hJ hXJ
      (fun x j => (balancedCredits [0, 1, 2] [1, 2, 0] (balanced [0, 1, 2] [1, 2, 0] x)
        {(j : ℕ)}).1 < (balancedCredits [0, 1, 2] [1, 2, 0] (balanced [0, 1, 2] [1, 2, 0] x)
        {(j : ℕ)}).2)).trans ?_
    have : (univ.filter fun p : Bool × Fin 3 => (balancedCredits [0, 1, 2] [1, 2, 0]
        (balanced [0, 1, 2] [1, 2, 0] p.1) {(p.2 : ℕ)}).1 < (balancedCredits [0, 1, 2]
        [1, 2, 0] (balanced [0, 1, 2] [1, 2, 0] p.1) {(p.2 : ℕ)}).2) =
        {(true, 1), (true, 2), (false, 0), (false, 2)} := by
      decide
    rw [this, sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)]
    linarith

end Cslib.InformationRetrieval.Interleaving
