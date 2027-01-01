/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ScottishBook38
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rare disconnection of a random k-out graph

Each label chooses $k$ distinct other labels uniformly, independently of the other rows.
A friendship chain can follow a choice in either direction. The observable is the same
`KOutConnectedProb` for which `ScottishBook38Wanted.k_out_connectivity_threshold` gives
convergence to one when $k\ge2$ is fixed. Here we determine the first nonzero term of
its failure probability. We do not ask about strong directed connectivity or failure of
$k$-vertex-connectivity.

No nonempty closed side can contain fewer than $k+1$ labels. At size $k+1$, a vertex
must choose every other label on its side, so a smallest closed side is an isolated
clique. We compute its expected count and show it has the desired leading constant.
Two distinct smallest closed sides must be disjoint. For $n\ge4(k+1)$ their union has at
most $n/2$ labels, so it witnesses a larger closed cut of size at most $n/2$. This allows us
to bound both the multiple counting of small cliques and the probability of any different
failure structure by larger-cut first moments.

For a fixed $k\ge2$ and $n\to\infty$, conditional on disconnection there is, with
probability tending to one, one $(k+1)$-clique and one connected remainder. The
balanced finite case $n=2(k+1)$ requires a factor of two: both components then have
the same size and either can be marked.

Source: A. Frieze and M. Karoński, *Introduction to Random Graphs*, §22.1, pp. 493–494,
for the model and cut enumeration. Their §22.6, p. 513, attributes the order
$\Theta(n^{-(k^2-1)})$ to Sood–Yağan (not read; unverified). The sharp equivalent,
constant and conditional component description are derived here.
-/

noncomputable section
open Finset Filter Topology SimpleGraph
open MathlibExt.Probability.ScottishBook38Wanted
namespace MathlibExt.Probability.KOutRareDisconnection
variable {n k : ℕ}

private abbrev V (n : ℕ) := Finset (Fin n)

private abbrev Ω (n : ℕ) := Fin n → Finset (Fin n)

private def Valid (k : ℕ) (c : Ω n) := ∀ i, (c i).card = k ∧ i ∉ c i

private def tables (k : ℕ) (b : Fin n → V n) :=
    Fintype.piFinset fun i ↦ ((b i).erase i).powersetCard k

private def allT (k n : ℕ) := tables k (fun _ : Fin n ↦ univ)

private lemma valid {c : Ω n} : c ∈ allT k n ↔ Valid k c := by
  simp [allT, tables, Valid, Fintype.mem_piFinset, mem_powersetCard, subset_erase, and_comm]

private lemma total (k n : ℕ) : (allT k n).card = (n - 1).choose k ^ n := by
  simp [allT, tables, Fintype.card_piFinset, card_powersetCard, card_erase_of_mem]

private lemma pos {k n : ℕ} (hn : k < n) : (0 : ℝ) < (allT k n).card := by
  rw [total]
  exact_mod_cast pow_pos (Nat.choose_pos (by omega : k ≤ n - 1)) n

/-- **A cut with no crossing choice.** An arc preserves membership in the
set regardless of which endpoint initiated the choice.

Source: the cut enumeration of Frieze–Karoński,
[§22.1, pp. 493–494](https://www.math.cmu.edu/~af1p/Book.pdf#page=503). -/
@[expose] public def Closed (c : Fin n → Finset (Fin n)) (S : Finset (Fin n)) :=
  ∀ x y, y ∈ c x → (x ∈ S ↔ y ∈ S)

private lemma closed_compl {c : Ω n} {S : V n} (h : Closed c S) : Closed c Sᶜ :=
    fun x y e ↦ by simpa using not_congr (h x y e)

private lemma closed_inter {c : Ω n} {S T : V n} (h : Closed c S) (v : Closed c T) :
    Closed c (S ∩ T) := fun x y e ↦ by simp only [mem_inter, h x y e, v x y e]

private lemma closed_union {c : Ω n} {S T : V n} (h : Closed c S) (v : Closed c T) :
    Closed c (S∪T) := fun x y e ↦ by simp only [mem_union, h x y e, v x y e]

private lemma reaches {c : Ω n} {S : V n} (h : Closed c S) {a b} (r : KOutReachable n c a b) :
    a ∈ S ↔ b ∈ S := by
  obtain ⟨m, p, rfl, rfl, f⟩ := r
  have row (i : Fin (m + 1)) : p 0 ∈ S ↔ p i ∈ S := by
    induction i using Fin.induction with
    | zero =>
      rfl
    | succ i ih =>
      rcases f i with l | r
      · exact ih.trans (h _ _ l).symm
      · exact ih.trans (h _ _ r)
  exact row _

private lemma cut_not_con {c : Ω n} {S : V n} (cl : Closed c S) (a : S.Nonempty) (b : Sᶜ.Nonempty) :
    ¬ KOutConnected n c := by
  obtain ⟨x, hx⟩ := a
  obtain ⟨y, hy⟩ := b
  intro co
  exact (mem_compl.mp hy) ((reaches cl (co x y)).mp hx)

private def graph (c : Ω n) := SimpleGraph.fromRel (fun i j ↦ j ∈ c i)

private lemma path_iff {c : Ω n} (val : Valid k c) (x y : Fin n) :
    (graph c).Reachable x y ↔ KOutReachable n c x y := by
  constructor
  · rintro ⟨w⟩
    exact ⟨w.length, fun j ↦ w.getVert j, w.getVert_zero, w.getVert_length, fun i ↦
        (w.adj_getVert_succ i.isLt).2.symm⟩
  · rintro ⟨m, p, rfl, rfl, l⟩
    have f (i : Fin (m + 1)) : (graph c).Reachable (p 0) (p i) := by
      induction i using Fin.induction with
      | zero =>
        exact SimpleGraph.Reachable.refl _
      | succ i ih =>
        apply ih.trans
        apply SimpleGraph.Adj.reachable
        have e := l i
        refine ⟨?_, e.symm⟩
        intro eq
        rcases e with e | e
        · exact (val _).2 (eq ▸ e)
        · exact (val _).2 (eq.symm ▸ e)
    exact f _

private def component (c : Ω n) (i : Fin n) := by
  classical exact univ.filter fun j ↦ (graph c).Reachable i j

private lemma mem_comp {c : Ω n} {i j} : j ∈ component c i ↔ (graph c).Reachable i j := by
  classical simp [component]

private lemma comp_closed {c : Ω n} (v : Valid k c) (i : Fin n) : Closed c (component c i) := by
  intro a b h
  have adj : (graph c).Adj a b := ⟨fun e ↦ (v _).2 (e ▸ h), Or.inl h⟩
  simp only [mem_comp]
  exact ⟨fun r ↦ r.trans adj.reachable, fun r ↦ r.trans adj.symm.reachable⟩

private lemma min_size {c : Ω n} (v : Valid k c) {S : V n} (h : Closed c S) (ne : S.Nonempty) :
    k + 1 ≤ S.card := by
  obtain ⟨x, hx⟩ := ne
  have sub : insert x (c x) ⊆ S := by
    intro y hy
    rcases mem_insert.mp hy with rfl | e
    · exact hx
    · exact (h x y e).mp hx
  simpa [card_insert_of_notMem (v x).2, (v x).1] using card_le_card sub

private lemma small_cut {c : Ω n} (v : Valid k c) (no : ¬ KOutConnected n c) : ∃ S :
    V n, Closed c S ∧ k + 1 ≤ S.card ∧ S.card ≤ n / 2 := by
  obtain ⟨x, y, h⟩ : ∃ x y, ¬ KOutReachable n c x y := by
    simpa [KOutConnected] using no
  let S := component c x
  have a : x ∈ S := mem_comp.mpr (.refl _)
  have b : y ∈ Sᶜ := mem_compl.mpr (mt (path_iff v x y).mp h ∘ mem_comp.mp)
  have c1 := comp_closed v x
  have c2 := closed_compl c1
  have sizes := card_compl_add_card S
  rw [Fintype.card_fin] at sizes
  by_cases sz : S.card ≤ n / 2
  · exact ⟨S, c1, min_size v c1 ⟨_, a⟩, sz⟩
  · exact ⟨Sᶜ, c2, min_size v c2 ⟨_, b⟩, by omega⟩

private lemma dis_or_eq {c : Ω n} (v : Valid k c) {S T : V n} (s : Closed c S) (t : Closed c T)
    (cs : S.card = k + 1) (ct : T.card = k + 1) : Disjoint S T ∨ S = T := by
  by_cases d : Disjoint S T
  · exact Or.inl d
  · right
    obtain ⟨i, hi, hj⟩ := Finset.not_disjoint_iff.mp d
    have h := min_size v (closed_inter s t) ⟨i, mem_inter.mpr ⟨hi, hj⟩⟩
    have a := eq_of_subset_of_card_le inter_subset_left (cs ▸ h)
    have b := eq_of_subset_of_card_le inter_subset_right (ct ▸ h)
    exact a.symm.trans b

/-- **The two components on the rare failure event.** The small side has exactly
$k+1$ labels. Its vertices choose all the other vertices there; the complement
is nonempty and connected. The equivalence uses the Scottish Book friendship
chains, so this says there are no additional components or crossings.

Source: the sharp conditional description is derived here for the model of
Frieze–Karoński, [§22.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=503). -/
@[expose] public def CliqueRemainder (k : ℕ) (c : Fin n → Finset (Fin n)) :=
  ∃ S : Finset (Fin n), S.card = k + 1 ∧ Sᶜ.Nonempty ∧ (∀ i ∈ S, c i = S.erase i) ∧
    ∀ x y, KOutReachable n c x y ↔ (x ∈ S ↔ y ∈ S)

private lemma forced {c : Ω n} (v : Valid k c) {S : V n} (s : Closed c S)
    (size : S.card = k + 1) {i} (hi : i ∈ S) : c i = S.erase i := by
  apply eq_of_subset_of_card_le
  · exact fun y hy ↦ mem_erase.mpr ⟨fun e ↦ (v i).2 (e ▸ hy), (s _ _ hy).mp hi⟩
  · rw [card_erase_of_mem hi, size, (v i).1]
    omega

-- If the complement of a minimal clique splits, one exterior component or its
-- relative complement is small. Its union with the first clique is a larger cut.
private lemma good_of_no_larger {c : Ω n} (v : Valid k c) (hn : 4 * (k + 1) ≤
    n) (no : ¬ KOutConnected n c)
    (noBig : ∀ U : V n, Closed c U → k + 2 ≤ U.card → U.card ≤ n / 2 → False) :
        CliqueRemainder k c := by
  obtain ⟨S, s, lo, hi⟩ := small_cut v no
  have sm : S.card = k + 1 := by
    by_contra h
    exact noBig S s (by omega) hi
  have sizes := card_compl_add_card S
  rw [Fintype.card_fin] at sizes
  refine ⟨S, sm, card_pos.mp (by omega), fun i h ↦ forced v s sm h, ?_⟩
  intro x y
  refine ⟨reaches s, ?_⟩
  intro same
  by_cases xs : x ∈ S
  · have ys := same.mp xs
    apply (path_iff v x y).mp
    by_cases e : x = y
    · exact e ▸ .refl _
    · exact (show (graph c).Adj x y from ⟨e,
          Or.inl (by change y ∈ c x; rw [forced v s sm xs]; exact mem_erase.mpr ⟨Ne.symm e,
          ys⟩)⟩).reachable
  · by_contra sep
    have ys := mt same.mpr xs
    let T := component c x
    have t := comp_closed v x
    have tx : x ∈ T := mem_comp.mpr (.refl _)
    have ty : y ∉ T := mt (fun h ↦ (path_iff v x y).mp (mem_comp.mp h)) sep
    have sub : T ⊆ Sᶜ := fun z hz ↦ mem_compl.mpr (mt (reaches s ((path_iff v x z).mp
        (mem_comp.mp hz))).mpr xs)
    let B := Sᶜ \ T
    have bc : Closed c B := by
      intro a b e
      change a ∈ Sᶜ \ T ↔ b ∈ Sᶜ \ T
      simp only [Finset.mem_sdiff, mem_compl]
      rw [s a b e, t a b e]
    have by' : y ∈ B := mem_sdiff.mpr ⟨mem_compl.mpr ys, ty⟩
    have bt := card_sdiff_of_subset sub
    change B.card = Sᶜ.card - T.card at bt
    obtain ⟨U, u, ne, subU, half⟩ : ∃ U :
        V n, Closed c U ∧ U.Nonempty ∧ U ⊆ Sᶜ ∧ U.card ≤ n / 2 := by
      by_cases le : T.card ≤ n / 2
      · exact ⟨T, t, ⟨x, tx⟩, sub, le⟩
      · exact ⟨B, bc, ⟨y, by'⟩, sdiff_subset, by omega⟩
    have usize : U.card = k + 1 := by
      have sz := min_size v u ne
      by_contra h
      exact noBig U u (by omega) half
    have dis : Disjoint S U := Finset.disjoint_left.mpr (fun _ a b ↦ (mem_compl.mp (subU b)) a)
    apply noBig (S∪U) (closed_union s u) <;> rw [card_union_of_disjoint dis, sm, usize] <;> omega

private lemma good_dis {c : Ω n} (good : CliqueRemainder k c) : ¬ KOutConnected n c := by
  obtain ⟨S, sc, ⟨b, hb⟩, _, all⟩ := good
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < S.card by omega)
  intro con
  exact (mem_compl.mp hb) (((all a b).mp (con a b)).mp ha)

/-- **Probability of an event on Scottish Book choice assignments.** The rows choose
independently, each a uniform set of $k$ distinct other labels. As for `KOutConnectedProb`, use
zero when there are no valid assignments.

Source: Frieze–Karoński, [§22.1, p. 493](https://www.math.cmu.edu/~af1p/Book.pdf#page=503). -/
@[expose] public def probability (k n : ℕ) (E : (Fin n → Finset (Fin n)) → Prop) :=
  (({c : Fin n → Finset (Fin n) | (∀ i, (c i).card = k ∧ i ∉ c i) ∧ E c} : Set _).ncard : ℝ) /
    (({c : Fin n → Finset (Fin n) | ∀ i, (c i).card = k ∧ i ∉ c i} : Set _).ncard : ℝ)

/-- **Size of the choice-table sample space.** The rows are labeled and independent;
reciprocal choices do not identify two different tables.

Source: Frieze–Karoński, [§22.1, p. 493](https://www.math.cmu.edu/~af1p/Book.pdf#page=503). -/
public theorem table_count (n k : ℕ) :
    ({c : Fin n → Finset (Fin n) | ∀ i, (c i).card = k ∧ i ∉ c i} : Set _).ncard =
      (n - 1).choose k ^ n := by
  have eq : {c : Ω n | ∀ i, (c i).card = k ∧ i ∉ c i} = ↑(allT k n) := Set.ext fun _ ↦ valid.symm
  rw [eq, Set.ncard_coe_finset, total]

private def avg (k n : ℕ) (f : Ω n → ℝ) := (∑ c ∈ allT k n, f c) / (allT k n).card
open scoped Classical in
private lemma as_avg (E : Ω n → Prop) :
    probability k n E = avg k n (fun c ↦ if E c then 1 else 0) := by
  classical
  have a : {c : Ω n | ∀ i, (c i).card = k ∧ i ∉ c i}=↑(allT k n) := Set.ext fun _ ↦ valid.symm
  have e : {c : Ω n | (∀ i, (c i).card = k ∧ i ∉ c i) ∧ E c}=↑((allT k n).filter E) := by
    ext c
    simp only [Set.mem_ofPred_eq, mem_coe, mem_filter, valid, Valid]
  rw [probability, a, e, Set.ncard_coe_finset, Set.ncard_coe_finset]
  simp [avg]

/-- **Failure is the complement of Scottish Book connectivity.** The assumption
$k<n$ ensures a positive denominator, so complementation is valid.

Source: probability normalization in the
[§22.1 model](https://www.math.cmu.edu/~af1p/Book.pdf#page=503)
of Frieze–Karoński. -/
public theorem failure_probability (hn : k < n) :
    probability k n (fun c ↦ ¬ KOutConnected n c) = 1 - KOutConnectedProb k n := by
  classical
  change _ = 1 - probability k n (KOutConnected n)
  rw [as_avg (fun c ↦ ¬ KOutConnected n c), as_avg (KOutConnected n)]
  unfold avg
  rw [sum_congr rfl (g := fun c ↦ 1 - (if KOutConnected n c then (1 : ℝ) else 0))
    (fun c _ ↦ by by_cases h : KOutConnected n c <;> simp [h]), sum_sub_distrib, sub_div]
  simp [div_self (pos hn).ne']

private def cutValue (k n j : ℕ) := (((j - 1).choose k : ℝ) / (n - 1).choose k) ^ j *
    (((n - j - 1).choose k : ℝ) / (n - 1).choose k) ^ (n - j)

private def weight (k n j : ℕ) := (n.choose j : ℝ) * cutValue k n j

private def cuts (c : Ω n) (j : ℕ) :=
    (univ : V n).powersetCard j |>.filter (fun S ↦ ∀ x y, y ∈ c x → (x ∈ S ↔ y ∈ S))

private lemma mem_cut {c : Ω n} {j} {S : V n} : S ∈ cuts c j ↔ S.card = j ∧ Closed c S := by
  simp [cuts, Closed]

/-- **Exact probability of a prescribed closed cut.** Both sets of rows must
choose internally: preventing only outgoing choices from the marked side is
not enough for an undirected separation.

Source: the cut count in Frieze–Karoński,
[§22.1, proof of Theorem 22.2](https://www.math.cmu.edu/~af1p/Book.pdf#page=504),
with no vertices deleted. -/
public theorem cut_probability (n k : ℕ) (S : Finset (Fin n)) :
    probability k n (fun c ↦ Closed c S) =
      (((S.card - 1).choose k : ℝ) / (n - 1).choose k) ^ S.card *
      (((n - S.card - 1).choose k : ℝ) / (n - 1).choose k) ^ (n - S.card) := by
  classical
  let side (i : Fin n) := if i ∈ S then S else Sᶜ
  have rows : (allT k n).filter (fun c ↦ Closed c S) = tables k side := by
    ext c
    rw [mem_filter, valid, tables, Fintype.mem_piFinset]
    simp only [mem_powersetCard, subset_erase]
    constructor
    · rintro ⟨v, cl⟩ i
      refine ⟨⟨?_, (v i).2⟩, (v i).1⟩
      intro y hy
      have eq := cl i y hy
      by_cases hi : i ∈ S <;> simp_all [side]
    · intro h
      refine ⟨fun i ↦ ⟨(h i).2, (h i).1.2⟩, ?_⟩
      intro i j hj
      have m := (h i).1.1 hj
      by_cases hi : i ∈ S <;> simp_all [side]
  have count : (tables k side).card = (S.card - 1).choose k ^ S.card *
      (n - S.card - 1).choose k ^ (n - S.card) := by
    rw [tables, Fintype.card_piFinset]
    have term (i : Fin n) : (((side i).erase i).powersetCard k).card =
        if i ∈ S then (S.card - 1).choose k else (n - S.card - 1).choose k := by
      by_cases hi : i ∈ S <;> simp [side, hi, card_erase_of_mem, card_compl]
    simp_rw [term]
    rw [prod_ite]
    simp [← compl_eq_univ_sdiff, ← sdiff_eq_filter, card_compl]
  rw [as_avg, avg, sum_boole, rows, count, total, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_pow, div_pow, div_pow, div_mul_div_comm, ← pow_add, Nat.add_sub_of_le (show S.card ≤
    n by simpa using card_le_card (subset_univ S))]

private lemma esum {α : Type*} (T : Finset α) (f : α → Ω n → ℝ) :
    avg k n (fun c ↦ ∑ i ∈ T, f i c) = ∑ i ∈ T, avg k n (f i) := by
  unfold avg
  rw [sum_comm, sum_div]

private lemma ecut (j : ℕ) : avg k n (fun c ↦ ((cuts c j).card : ℝ)) = weight k n j := by
  classical
  have eq (c : Ω n) : ((cuts c j).card : ℝ) = ∑ S ∈ (univ : V n).powersetCard j,
      if Closed c S then 1 else 0 := by
    rw [sum_boole]
    unfold cuts
    apply congrArg (fun q : Finset (V n) ↦ (q.card : ℝ))
    apply Finset.filter_congr
    intro S _
    rfl
  simp_rw [eq]
  rw [esum]
  simp_rw [← as_avg fun c ↦ Closed c _, cut_probability]
  have e (S : V n) (hs : S ∈ univ.powersetCard j) : cutValue k n S.card = cutValue k n j :=
      congrArg _ (mem_powersetCard.mp hs).2
  change (∑ S ∈ (univ : V n).powersetCard j, cutValue k n S.card) = _
  rw [sum_congr rfl e]
  simp [weight, nsmul_eq_mul]

private def big (n k : ℕ) := Icc (k + 2) (n / 2)

private def extra (k n : ℕ) := ∑ j ∈ big n k, weight k n j

private def many (k : ℕ) (c : Ω n) := ∑ j ∈ big n k, (cuts c j).card

private lemma Ebig (k n : ℕ) : avg k n (fun c ↦ (many k c : ℝ)) = extra k n := by
  unfold many extra
  push_cast
  rw [esum]
  simp_rw [ecut]
-- A repeated smallest witness is charged to a closed union of size 2(k+1).
open scoped Classical in
private lemma counts {c : Ω n} (v : Valid k c) (hn : 4 * (k + 1) ≤ n) :
    let X := (cuts c (k + 1)).card
    let Y := many k c
    let D := if ¬ KOutConnected n c then 1 else 0
    let G := if CliqueRemainder k c then 1 else 0
    X ≤ D + (2 * (k + 1)).choose (k + 1) * Y ∧ D ≤ X + Y ∧ D ≤ G + Y := by
  classical
  intro X Y D G
  have hit {j} {S : V n} (cl : Closed c S) (cs : S.card = j) (hb : j ∈ big n k) : 1 ≤ Y := by
    have h := card_pos.mpr ⟨S, mem_cut.mpr ⟨cs, cl⟩⟩
    exact h.trans_le (single_le_sum (f := fun j ↦ (cuts c j).card) (fun _ _ ↦ Nat.zero_le _) hb)
  have sep (S : V n) (hs : S ∈ cuts c (k + 1)) : ¬ KOutConnected n c := by
    obtain ⟨sc, cl⟩ := mem_cut.mp hs
    have non : Sᶜ.Nonempty := card_pos.mp (by rw [card_compl, Fintype.card_fin, sc]; omega)
    exact cut_not_con cl (card_pos.mp (by omega)) non
  have bd : X ≤ D + (2 * (k + 1)).choose (k + 1) * Y := by
    by_cases two : 2 ≤ X
    · have cover : cuts c (k + 1) ⊆
          (cuts c (2 * (k + 1))).biUnion (fun U ↦ U.powersetCard (k + 1)) := by
        intro S hs
        have non : ((cuts c (k + 1)).erase S).Nonempty :=
            card_pos.mp (by rw [card_erase_of_mem hs]; change 0 < X - 1; omega)
        obtain ⟨T, hT⟩ := non
        obtain ⟨ne, ht⟩ := mem_erase.mp hT
        obtain ⟨sc, s⟩ := mem_cut.mp hs
        obtain ⟨tc, t⟩ := mem_cut.mp ht
        have d := (dis_or_eq v s t sc tc).resolve_right (Ne.symm ne)
        refine mem_biUnion.mpr ⟨S∪T, mem_cut.mpr ⟨?_, closed_union s t⟩, mem_powersetCard.mpr
            ⟨subset_union_left, sc⟩⟩
        rw [card_union_of_disjoint d, sc, tc]
        omega
      have b := (card_le_card cover).trans card_biUnion_le
      have i : 2 * (k + 1) ∈ big n k := mem_Icc.mpr ⟨by omega, by omega⟩
      have y := single_le_sum (f := fun j ↦ (cuts c j).card) (fun _ _ ↦ Nat.zero_le _) i
      have z : (∑ U ∈ cuts c (2 * (k + 1)), (U.powersetCard (k + 1)).card) =
          (cuts c (2 * (k + 1))).card * (2 * (k + 1)).choose (k + 1) := by
        rw [sum_congr rfl (g := fun _ ↦ (2 * (k + 1)).choose (k + 1)) (fun U h ↦
          by rw [card_powersetCard, (mem_cut.mp h).1])]
        simp
      rw [z] at b
      apply b.trans
      change (cuts c (2 * (k + 1))).card * _ ≤ D + _ * Y
      rw [Nat.mul_comm _ Y]
      exact (Nat.mul_le_mul_right _ y).trans (Nat.le_add_left _ _)
    · by_cases z : X = 0
      · omega
      · obtain ⟨S, hs⟩ := card_pos.mp (show 0 < (cuts c (k + 1)).card by change 0 < X; omega)
        have d : D = 1 := ite_eq_left (sep S hs)
        omega
  refine ⟨bd, ?_, ?_⟩
  · by_cases no : ¬ KOutConnected n c
    · rw [show D = 1 from ite_eq_left no]
      obtain ⟨S, s, lo, hi⟩ := small_cut v no
      by_cases m : S.card = k + 1
      · have a : 0 < X := card_pos.mpr ⟨S, mem_cut.mpr ⟨m, s⟩⟩
        omega
      · have y := hit s rfl (mem_Icc.mpr ⟨by omega, hi⟩)
        omega
    · rw [show D = 0 from ite_eq_right no]
      omega
  · by_cases no : ¬ KOutConnected n c
    · rw [show D = 1 from ite_eq_left no]
      by_cases z : 0 < Y
      · omega
      · have g := good_of_no_larger v hn no (fun U u lo hi ↦ by
          have a := hit u rfl (mem_Icc.mpr ⟨lo, hi⟩); omega)
        rw [show G = 1 from ite_eq_left g]
        omega
    · rw [show D = 0 from ite_eq_right no]
      omega

private lemma avg_add (f g : Ω n → ℝ) : avg k n (fun c ↦ f c + g c) = avg k n f + avg k n g := by
  simp [avg, sum_add_distrib, add_div]

private lemma avg_mul (a : ℝ) (f : Ω n → ℝ) : avg k n (fun c ↦ a * f c) = a * avg k n f := by
  simp only [avg, ← mul_sum, mul_div_assoc]

private lemma mono {f g : Ω n → ℝ} (le : ∀ c ∈ allT k n, f c ≤ g c) : avg k n f ≤ avg k n g :=
    div_le_div_of_nonneg_right (sum_le_sum le) (Nat.cast_nonneg _)

private lemma good_le (k n : ℕ) : probability k n (CliqueRemainder k) ≤ probability k n (fun c ↦
    ¬ KOutConnected n c) := by
  rw [as_avg, as_avg]
  apply mono
  intro c _
  by_cases h : CliqueRemainder k c
  · simp [h, good_dis h]
  · simp [h]
    split_ifs <;> norm_num

private lemma sandwich {k n : ℕ} (hn : 4 * (k + 1) ≤ n) :
    let F := 1 - KOutConnectedProb k n
    let G := probability k n (CliqueRemainder k)
    weight k n (k + 1) - (2 * (k + 1)).choose (k + 1) * extra k n ≤ F ∧ F ≤ weight k n (k + 1) +
        extra k n ∧ F - extra k n ≤ G := by
  classical
  intro F G
  let x (c : Ω n) := ((cuts c (k + 1)).card : ℝ)
  let y (c : Ω n) := (many k c : ℝ)
  let D (c : Ω n) := @ite ℝ (¬ KOutConnected n c) (Classical.propDecidable _) 1 0
  let C (c : Ω n) := @ite ℝ (CliqueRemainder k c) (Classical.propDecidable _) 1 0
  let L := ((2 * (k + 1)).choose (k + 1) : ℝ)
  have h (c : Ω n) (hc : c ∈ allT k n) :
      x c ≤ D c + L * y c ∧ D c ≤ x c + y c ∧ D c ≤ C c + y c := by
    have t := counts (valid.mp hc) hn
    dsimp only at t
    by_cases a : ¬ KOutConnected n c <;> by_cases b :
        CliqueRemainder k c <;> simp only [D, C, x, y, L, a, b, ite_true, ite_false,
        not_false_eq_true] at * <;> exact_mod_cast t
  have a := mono (fun c hc ↦ (h c hc).1)
  have b := mono (fun c hc ↦ (h c hc).2.1)
  have d := mono (fun c hc ↦ (h c hc).2.2)
  have eD : avg k n D = F := (as_avg (fun c ↦ ¬ KOutConnected n c)).symm.trans (failure_probability
      (by omega))
  have eC : avg k n C = G := (as_avg (CliqueRemainder k)).symm
  have X : avg k n x = weight k n (k + 1) := ecut _
  have Y : avg k n y = extra k n := Ebig ..
  rw [avg_add, avg_mul, X, Y, eD] at a
  rw [avg_add, X, Y, eD] at b
  rw [avg_add, Y, eD, eC] at d
  exact ⟨sub_le_iff_le_add.mpr a, b, sub_le_iff_le_add.mpr d⟩
open scoped Classical in
private lemma boundary {k n : ℕ} (hn : n = 2 * (k + 1)) {c : Ω n} (hc : Valid k c) :
    (cuts c (k + 1)).card = if ¬ KOutConnected n c then 2 else 0 := by
  classical
  by_cases h : ¬ KOutConnected n c
  · rw [ite_eq_left h]
    obtain ⟨S, s, lo, hi⟩ := small_cut hc h
    have m : S.card = k + 1 := by
      omega
    have mc : Sᶜ.card = k + 1 := by
      rw [card_compl, Fintype.card_fin, m]
      omega
    have sides : cuts c (k + 1) = {S, Sᶜ} := by
      ext T
      rw [mem_cut, mem_insert, mem_singleton]
      constructor
      · rintro ⟨tc, t⟩
        rcases dis_or_eq hc t s tc m with d | eq
        · right
          apply eq_of_subset_of_card_le (fun i h ↦ mem_compl.mpr (Finset.disjoint_left.mp d h))
          rw [mc, tc]
        · exact Or.inl eq
      · rintro (rfl | rfl)
        · exact ⟨m, s⟩
        · exact ⟨mc, closed_compl s⟩
    rw [sides, card_pair]
    intro eq
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < S.card by omega)
    exact mem_compl.mp (eq ▸ hx) hx
  · rw [ite_eq_right h, card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro S hs
    obtain ⟨sc, s⟩ := mem_cut.mp hs
    have non : Sᶜ.Nonempty := card_pos.mp (by rw [card_compl, Fintype.card_fin, sc]; omega)
    exact h (cut_not_con s (card_pos.mp (by omega)) non)

/-- **The balanced boundary.** At $n=2(k+1)$ any disconnected assignment consists
of two $(k+1)$-cliques. Counting the distinguished closed sides counts every
failure twice, not once.

Source: derived here from the cut enumeration of Frieze–Karoński,
[§22.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=504). -/
public theorem balanced_failure (k n : ℕ) (hn : n = 2 * (k + 1)) :
    1 - KOutConnectedProb k n = (n.choose (k + 1) : ℝ) / (2 * ((n - 1).choose k : ℝ) ^ n) := by
  classical
  have eq (c : Ω n) (hc : c ∈ allT k n) :
      ((cuts c (k + 1)).card : ℝ) = 2 * (@ite ℝ (¬ KOutConnected n c)
      (Classical.propDecidable _) 1 0) := by
    rw [boundary hn (valid.mp hc)]
    by_cases no : ¬ KOutConnected n c <;> simp [no]
  have z := ecut (n := n) (k := k) (k + 1)
  rw [avg, sum_congr rfl eq, ← mul_sum, mul_div_assoc] at z
  change 2 * avg k n _ = _ at z
  rw [← as_avg (fun c ↦ ¬ KOutConnected n c), failure_probability (by omega)] at z
  unfold weight cutValue at z
  have a : n - (k + 1) = k + 1 := by
    omega
  rw [a, Nat.add_sub_cancel, Nat.choose_self, Nat.cast_one, ← pow_add, show k + 1 + (k + 1) =
    n by omega] at z
  apply (eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero n (by exact_mod_cast (Nat.choose_pos
      (by omega : k ≤ n - 1)).ne')))).mpr
  rw [div_pow, one_pow, ← mul_div_assoc, mul_one] at z
  rw [eq_div_iff (pow_ne_zero n (by exact_mod_cast (Nat.choose_pos (by omega : k ≤
    n - 1)).ne'))] at z
  linarith only [z]

/-- **Mean number of distinguished closed sides.** The expected number is the
sum over labeled sets, not the probability that there exists such a set.
In particular both sides count separately in a balanced separation.

Source: cut enumeration of Frieze–Karoński,
[§22.1, pp. 493–494](https://www.math.cmu.edu/~af1p/Book.pdf#page=503). -/
@[expose] public def expectedCuts (k n j : ℕ) := ∑ S ∈ (univ : Finset (Fin n)).powersetCard j,
  probability k n (fun c ↦ Closed c S)

/-- **Closed-side first moment by size.** Choose the marked labels and impose the
row restrictions on both sides. For $j=k+1$, each row inside is forced.

Source: Frieze–Karoński, [§22.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=504),
for the cut argument. -/
public theorem expectedCuts_eq (k n j : ℕ) :
    expectedCuts k n j = (n.choose j : ℝ) * (((j - 1).choose k : ℝ) / (n - 1).choose k) ^ j *
      (((n - j - 1).choose k : ℝ) / (n - 1).choose k) ^ (n - j) := by
  unfold expectedCuts
  simp_rw [cut_probability]
  change (∑ S ∈ (univ : V n).powersetCard j, cutValue k n S.card) = _
  rw [sum_congr rfl (g := fun _ ↦ cutValue k n j) (fun S h ↦ congrArg _ (mem_powersetCard.mp h).2)]
  simp [cutValue, nsmul_eq_mul, mul_assoc]

/-- **Finite error bounds for $n\ge4(k+1)$ from nonminimal cut sizes.** Write $M$ for the expected
number of closed $(k+1)$-sets and $R$ for the expected number of closed sides of
sizes $k+2$ through $\lfloor n/2\rfloor$. A multiple count of minimal components
is charged to their union. Failure without the clique-and-remainder structure
has probability at most $R$.

Source: derived here from the cuts in Frieze–Karoński,
[§22.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=503). -/
public theorem finite_failure_bounds (k n : ℕ) (hn : 4 * (k + 1) ≤ n) :
    let F := 1 - KOutConnectedProb k n
    let M := expectedCuts k n (k + 1)
    let R := ∑ j ∈ Icc (k + 2) (n / 2), expectedCuts k n j
    M - ((2 * (k + 1)).choose (k + 1) : ℝ) * R ≤ F ∧ F ≤ M + R ∧
      F - probability k n (CliqueRemainder k) ≤ R := by
  have e (j : ℕ) : expectedCuts k n j = weight k n j := by
    rw [expectedCuts_eq]
    unfold weight cutValue
    ring
  dsimp only
  simp_rw [e]
  obtain ⟨a, b, c⟩ := sandwich hn
  exact ⟨a, b, by change _ ≤ extra k n; linarith only [c]⟩

/-- **No room for two components.** When valid assignments exist but $n < 2(k+1)$,
every assignment connects all labels: a nonempty closed side needs itself and
at least $k$ other labels.

Source: finite consequence derived here for Frieze–Karoński's
[§22.1 model](https://www.math.cmu.edu/~af1p/Book.pdf#page=503). -/
public theorem connected_below_double (n k : ℕ) (hk : k < n) (hn : n < 2 * (k + 1)) :
    KOutConnectedProb k n = 1 := by
  classical
  have eq : probability k n (fun c ↦ ¬ KOutConnected n c) = 0 := by
    rw [as_avg, avg]
    apply div_eq_zero_iff.mpr
    left
    apply sum_eq_zero
    intro c hc
    apply ite_eq_right
    intro no
    obtain ⟨S, _, lo, hi⟩ := small_cut (valid.mp hc) no
    omega
  rw [failure_probability hk] at eq
  linarith

private lemma falling (v k : ℕ) : (∏ i ∈ range k, ((v - i : ℕ) : ℝ)) = k.factorial *
    (v.choose k : ℝ) := by
  exact_mod_cast (Nat.descFactorial_eq_prod_range v k).symm.trans
      (Nat.descFactorial_eq_factorial_mul_choose v k)

private lemma ratios (x y k : ℕ) : ((x.choose k : ℝ) / y.choose k) = ∏ i ∈ range k,
    (((x - i : ℕ) : ℝ) / (y - i : ℕ)) := by
  rw [prod_div_distrib, falling, falling]
  field_simp

private lemma choose_bound {s n k : ℕ} (hs : 0 < s) (le : s ≤ n) (hk : k < n) :
    ((s - 1).choose k : ℝ) / (n - 1).choose k ≤ ((s : ℝ) / n) ^ k := by
  rw [ratios, ← card_range k, ← prod_const]
  rw [card_range]
  apply prod_le_prod₀ (fun _ _ ↦ by positivity)
  intro i hi
  have ik := mem_range.mp hi
  by_cases sm : i + 1 ≤ s
  · have ny : (0 : ℝ) < (n - 1 - i : ℕ) := by
      exact_mod_cast (show 0 < n - 1 - i by omega)
    have np : (0 : ℝ) < n := by
      exact_mod_cast (show 0 < n by omega)
    apply (div_le_div_iff₀ ny np).mpr
    push_cast [Nat.cast_sub (by omega : i ≤ s - 1), Nat.cast_sub (by omega : i ≤ n - 1),
        Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_sub (by omega : 1 ≤ n)]
    have m : (s : ℝ) ≤ n := by
      exact_mod_cast le
    nlinarith [mul_nonneg (sub_nonneg.mpr m) (show 0 ≤ (i : ℝ) + 1 by positivity)]
  · rw [show s - 1 - i = 0 by omega, Nat.cast_zero, zero_div]
    positivity

-- The full exponent k, rather than only two powers, matters in the scaled tail.
private lemma sharp_bound {s n k : ℕ} (hs : 0 < s) (hsn : s < n) (hk : k < n) (kp : 1 ≤ k) :
    weight k n s ≤ 1 / (n.choose s : ℝ) ^ (k - 1) := by
  let x := (s : ℝ) / n
  let y := ((n - s : ℕ) : ℝ) / n
  have x0 : 0 ≤ x := by
    dsimp [x]
    positivity
  have y0 : 0 ≤ y := by
    dsimp [y]
    positivity
  have xy : x + y = 1 := by
    dsimp [x, y]
    rw [← add_div, Nat.cast_sub hsn.le]
    field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast (show n ≠ 0 by omega)]
    ring
  let C : ℝ := n.choose s
  have cp : 0 < C := by
    dsimp [C]
    exact_mod_cast Nat.choose_pos hsn.le
  have one : C * (x ^ s * y ^ (n - s)) ≤ 1 := by
    have u := single_le_sum (f := fun j ↦ x ^ j * y ^ (n - j) * (n.choose j : ℝ)) (fun j _ ↦
        by positivity) (mem_range.mpr (show s < n + 1 by omega))
    simpa [← add_pow, xy, C, mul_comm (n.choose s : ℝ)] using u
  have pow_le := pow_le_pow_left₀ (mul_nonneg cp.le (mul_nonneg (pow_nonneg x0 _)
      (pow_nonneg y0 _))) one k
  have a := choose_bound hs hsn.le hk
  have b := choose_bound (by omega : 0 < n - s) (Nat.sub_le n s) hk
  apply (le_div_iff₀ (pow_pos cp (k - 1))).mpr
  unfold weight cutValue
  change C * (_ ^ s * _ ^ (n - s)) * C ^ (k - 1) ≤ 1
  calc
    _ ≤ C * ((x ^ k) ^ s * (y ^ k) ^ (n - s)) * C ^ (k - 1) := by
      gcongr
    _ = (C * (x ^ s * y ^ (n - s))) ^ k := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm k s,
        Nat.mul_comm k (n - s), show C ^ k = C ^ (k - 1) * C by rw [← pow_succ,
        Nat.sub_add_cancel kp]]
      ring
    _ ≤ _ := by
      simpa using pow_le

private lemma choose_mono {r j n : ℕ} (le : r ≤ j) (hi : j ≤ n / 2) : n.choose r ≤ n.choose j := by
  induction j, le using Nat.le_induction with
  | base =>
    rfl
  | succ j le ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

private lemma tail_bound (k n : ℕ) (hk : 2 ≤ k) (hn : 2 * (k + 3) ≤ n) : 0 ≤ extra k n ∧
    extra k n ≤ 1 / (n.choose (k + 2) : ℝ) ^ (k - 1) + n / (n.choose (k + 3) : ℝ) ^ (k - 1) := by
  have nn (j) : 0 ≤ weight k n j := by
    unfold weight cutValue
    positivity
  refine ⟨sum_nonneg (fun j _ ↦ nn j), ?_⟩
  unfold extra
  let J := big n k
  let a := k + 2
  let b := k + 3
  have ha : a ∈ J := mem_Icc.mpr ⟨le_rfl, by dsimp [a]; omega⟩
  have h (j : ℕ) (hj : j ∈ J.erase a) : weight k n j ≤ 1 / (n.choose b : ℝ) ^ (k - 1) := by
    obtain ⟨ne, m⟩ := mem_erase.mp hj
    obtain ⟨lo, hi⟩ := mem_Icc.mp m
    have bj : b ≤ j := by
      dsimp [a, b] at *
      omega
    apply (sharp_bound (by omega : 0 < j) (by omega : j < n) (by omega) (by omega : 1 ≤ k)).trans
    have coef : (0 : ℝ) < n.choose b := by exact_mod_cast Nat.choose_pos (by omega : b ≤ n)
    apply one_div_le_one_div_of_le (pow_pos coef _)
    apply pow_le_pow_left₀ (Nat.cast_nonneg _)
    exact_mod_cast choose_mono bj hi
  have u := sum_le_sum h
  rw [sum_const, nsmul_eq_mul] at u
  have card : (J.erase a).card ≤ n := by
    apply (card_le_card (erase_subset _ _)).trans
    dsimp [J, big]
    rw [Nat.card_Icc]
    omega
  have z := (sharp_bound (n := n) (s := a) (by dsimp [a]; omega) (by dsimp [a]; omega) (by omega)
      (by omega : 1 ≤ k))
  change (∑ j ∈ J, weight k n j) ≤ _
  rw [← sum_erase_add _ _ ha]
  have r := mul_le_mul_of_nonneg_right (show ((J.erase a).card : ℝ) ≤ n by exact_mod_cast card)
      (show (0 : ℝ) ≤ 1 / (n.choose b : ℝ) ^ (k - 1) by positivity)
  change _ ≤ 1 / (n.choose a : ℝ) ^ (k - 1) + n / (n.choose b : ℝ) ^ (k - 1)
  simp only [mul_one_div] at u r
  linarith only [u, z, r]

private lemma norm_choose (t j : ℕ) :
    Tendsto (fun n : ℕ ↦ ((n - t).choose j : ℝ) / (n : ℝ) ^ j) atTop (𝓝 (1 /
    (j.factorial : ℝ))) := by
  have limb (i : ℕ) : Tendsto (fun n : ℕ ↦ ((n - t - i : ℕ) : ℝ) / n) atTop (𝓝 1) := by
    have z := (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 :=
        ℝ)).const_mul (t + i : ℝ))
    rw [mul_zero, sub_zero] at z
    apply z.congr'
    filter_upwards [eventually_ge_atTop (t + i + 1)] with n hn
    push_cast [Nat.cast_sub (by omega : i ≤ n - t), Nat.cast_sub (by omega : t ≤ n)]
    field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast (show n ≠ 0 by omega)]
    ring
  have z := (tendsto_finsetProd (range j) (fun i _ ↦ limb i)).div_const (j.factorial : ℝ)
  simp only [prod_const_one] at z
  apply z.congr
  intro n
  rw [prod_div_distrib, falling, prod_const, card_range]
  field_simp

private lemma negligible (r E d : ℕ) (lt : E < r * d) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ E / (n.choose r : ℝ) ^ d) atTop (𝓝 0) := by
  let s := r * d - E
  have pos : 0 < s := by
    dsimp [s]
    omega
  have vanish : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) ^ s) atTop (𝓝 0) := by
    simpa [zero_pow pos.ne'] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).pow s
  have norm := (norm_choose 0 r).pow d
  simp only [Nat.sub_zero] at norm
  have z := vanish.div norm (by positivity)
  rw [zero_div] at z
  apply z.congr'
  filter_upwards [eventually_gt_atTop r] with n hn
  dsimp only [Pi.div_apply]
  have ne : (n : ℝ) ≠ 0 := by
    exact_mod_cast (show n ≠ 0 by omega)
  have c : (0 : ℝ) < n.choose r := by
    exact_mod_cast Nat.choose_pos hn.le
  rw [div_pow, div_pow, ← pow_mul, show r * d = s + E from (Nat.sub_add_cancel lt.le).symm, pow_add,
    one_pow]
  field_simp

private lemma tail_limit (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (k ^ 2 - 1) * extra k n) atTop (𝓝 0) := by
  let E := k ^ 2 - 1
  have eq : E + 1 = k * k := by
    dsimp [E]
    rw [sq, Nat.sub_add_cancel (by nlinarith)]
  have a : E < (k + 2) * (k - 1) := by
    zify [Nat.cast_sub (by omega : 1 ≤ k)] at *
    nlinarith
  have b : E + 1 < (k + 3) * (k - 1) := by
    zify [Nat.cast_sub (by omega : 1 ≤ k)] at *
    nlinarith
  have z := (negligible (k + 2) E (k - 1) a).add (negligible (k + 3) (E + 1) (k - 1) b)
  rw [add_zero] at z
  apply squeeze_zero' _ _ z
  · filter_upwards [eventually_ge_atTop (2 * (k + 3))] with n hn
    exact mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (tail_bound k n hk hn).1
  · filter_upwards [eventually_ge_atTop (2 * (k + 3))] with n hn
    have h := mul_le_mul_of_nonneg_left (tail_bound k n hk hn).2 (pow_nonneg
        (Nat.cast_nonneg n : (0 : ℝ) ≤ n) E)
    change (n : ℝ) ^ E * extra k n ≤ (n : ℝ) ^ E / (n.choose (k + 2) : ℝ) ^ (k - 1) + (n : ℝ) ^ (E +
        1) / (n.choose (k + 3) : ℝ) ^ (k - 1)
    rw [pow_succ (n : ℝ) E]
    convert h using 1
    ring

private def avoidRatio (k s n : ℕ) : ℝ := ((n - s - 1).choose k : ℝ) / (n - 1).choose k

-- The exterior rows avoid a prescribed s-set. Each of the k factors from
-- sampling without replacement contributes exp(-s) in the limit.
private lemma avoids (k s : ℕ) : Tendsto (fun n ↦ avoidRatio k s n ^ (n - s)) atTop
    (𝓝 (Real.exp (-(k * s : ℝ)))) := by
  let x (i n : ℕ) := -(s : ℝ) / ((n : ℝ) - (1 + i))
  have norm (i : ℕ) : Tendsto (fun n : ℕ ↦ (n : ℝ) * x i n) atTop (𝓝 (-(s : ℝ))) := by
    have small := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 + i : ℝ)
    have r := (tendsto_const_nhds (x := (1 : ℝ))).sub small
    rw [mul_zero, sub_zero] at r
    have z := (tendsto_const_nhds (x := -(s : ℝ))).div r one_ne_zero
    rw [div_one] at z
    apply z.congr'
    filter_upwards [eventually_ge_atTop (i + 2)] with n hn
    have nh : (0 : ℝ) < n := by
      exact_mod_cast (show 0 < n by omega)
    have le : (i : ℝ) + 1 < n := by
      exact_mod_cast (show i + 1 < n by omega)
    have ne : (1 : ℝ) - (1 + i) * (1 / n) ≠ 0 := by
      have p : (1 + i : ℝ) / n < 1 := (div_lt_one nh).mpr (by linarith)
      rw [mul_one_div]
      linarith
    change - (s : ℝ) / (1 - (1 + i) * (1 / n)) = _
    unfold x
    field_simp [nh.ne', ne, show (n : ℝ) - (1 + i) ≠ 0 by linarith]
  have a0 (i : ℕ) : Tendsto (fun n ↦ 1 + x i n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x :=
        (1 : ℝ))).add (ProbabilityTheory.tendsto_zero_of_tendsto_mul_atTop (norm i))
  have a (i : ℕ) : Tendsto (fun n ↦ (1 + x i n) ^ (n - s)) atTop (𝓝 (Real.exp (-(s : ℝ)))) := by
    have z := (Real.tendsto_one_add_pow_exp_of_tendsto (norm i)).div ((a0 i).pow s) (by simp)
    simp only [one_pow, div_one] at z
    apply z.congr'
    filter_upwards [eventually_ge_atTop s, (a0 i).eventually_ne one_ne_zero] with n ns ne
    exact (pow_sub₀ _ ne ns).symm
  have prod := tendsto_finsetProd (range k) (fun i _ ↦ a i)
  simp only [prod_const, card_range, ← Real.exp_nat_mul] at prod
  rw [mul_neg] at prod
  apply prod.congr'
  filter_upwards [eventually_ge_atTop (s + k + 2)] with n hn
  rw [avoidRatio, ratios, prod_pow]
  congr 1
  apply prod_congr rfl
  intro i hi
  have ik := mem_range.mp hi
  dsimp only [x]
  push_cast [Nat.cast_sub (by omega : i ≤ n - s - 1), Nat.cast_sub (by omega : 1 ≤ n - s),
      Nat.cast_sub (by omega : s ≤ n), Nat.cast_sub (by omega : i ≤ n - 1),
      Nat.cast_sub (by omega : 1 ≤ n)]
  have le : (i : ℝ) + 1 < n := by
    exact_mod_cast (show i + 1 < n by omega)
  field_simp [show (n : ℝ) - (1 + i) ≠ 0 by linarith, show (n : ℝ) - 1 - i ≠ 0 by linarith]
  ring

private def leading (k : ℕ) : ℝ := (k.factorial : ℝ) ^ (k + 1) * Real.exp (-(k * (k + 1) : ℝ)) /
    (k + 1).factorial

private lemma minimal_limit (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (k ^ 2 - 1) * weight k n (k + 1)) atTop (𝓝 (leading k)) := by
  let s := k + 1
  have a := (norm_choose 0 s).div ((norm_choose 1 k).pow s) (by positivity)
  have z := a.mul (avoids k s)
  simp only [Nat.sub_zero] at z
  have L : (1 / (s.factorial : ℝ)) / (1 / (k.factorial : ℝ)) ^ s * Real.exp (-(k * s : ℝ)) =
      leading k := by
    unfold leading
    dsimp [s]
    push_cast
    rw [div_pow, one_pow]
    field_simp
  rw [L] at z
  apply z.congr'
  filter_upwards [eventually_ge_atTop (k + 2)] with n hn
  have exp : k ^ 2 - 1 + s = k * s := by
    have u : 1 ≤ k ^ 2 := by
      nlinarith
    dsimp [s]
    rw [Nat.mul_add, mul_one, ← sq]
    omega
  have ne : (0 : ℝ) < n := by
    exact_mod_cast (show 0 < n by omega)
  change ((n.choose s : ℝ) / (n : ℝ) ^ s) / (((n - 1).choose k : ℝ) / (n : ℝ) ^ k) ^ s *
      avoidRatio k s n ^ (n - s) = _
  unfold weight cutValue
  rw [show k + 1 - 1 = k by omega, Nat.choose_self, Nat.cast_one]
  change _ = (n : ℝ) ^ (k ^ 2 - 1) * ((n.choose s : ℝ) * ((1 / (n - 1).choose k : ℝ) ^ s *
      avoidRatio k s n ^ (n - s)))
  rw [div_pow, ← pow_mul, ← exp, pow_add]
  field_simp [ne.ne']
  ring

private lemma master (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (k ^ 2 - 1) *
        (1 - KOutConnectedProb k n)) atTop (𝓝 (leading k)) ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (k ^ 2 - 1) *
        probability k n (CliqueRemainder k)) atTop (𝓝 (leading k)) := by
  have m := minimal_limit k hk
  have t := tail_limit k hk
  have lo := m.sub (t.const_mul (((2 * (k + 1)).choose (k + 1) : ℕ) : ℝ))
  have hi := m.add t
  rw [mul_zero, sub_zero] at lo
  rw [add_zero] at hi
  have f : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (k ^ 2 - 1) *
      (1 - KOutConnectedProb k n)) atTop (𝓝 (leading k)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
    · filter_upwards [eventually_ge_atTop (4 * (k + 1))] with n hn
      have u := mul_le_mul_of_nonneg_left (sandwich hn).1 (show 0 ≤
          (n : ℝ) ^ (k ^ 2 - 1) by positivity)
      linarith only [u]
    · filter_upwards [eventually_ge_atTop (4 * (k + 1))] with n hn
      have u := mul_le_mul_of_nonneg_left (sandwich hn).2.1 (show 0 ≤
          (n : ℝ) ^ (k ^ 2 - 1) by positivity)
      linarith only [u]
  refine ⟨f, ?_⟩
  have low := f.sub t
  rw [sub_zero] at low
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low f
  · filter_upwards [eventually_ge_atTop (4 * (k + 1))] with n hn
    have u := mul_le_mul_of_nonneg_left (sandwich hn).2.2 (show 0 ≤
        (n : ℝ) ^ (k ^ 2 - 1) by positivity)
    linarith only [u]
  · filter_upwards [eventually_gt_atTop k] with n hn
    have u := good_le k n
    rw [failure_probability hn] at u
    exact mul_le_mul_of_nonneg_left u (by positivity)

/-- **Sharp disconnection equivalent for fixed outdegree.** For fixed $k\ge2$,
$n^{k^2-1}(1-P_{k,n})$ tends to $(k!)^{k+1}e^{-k(k+1)}/(k+1)!$.
The probability is that of an undirected disconnection, not loss of
$k$-vertex-connectivity or strong connectivity of an oriented graph.

Source: Frieze–Karoński, [§22.1, pp. 493–494](https://www.math.cmu.edu/~af1p/Book.pdf#page=503),
for the model and cut enumeration; the equivalent and constant are derived here. -/
public theorem failure_equivalent (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (k ^ 2 - 1) * (1 - KOutConnectedProb k n)) atTop
      (𝓝 ((k.factorial : ℝ) ^ (k + 1) * Real.exp (-(k * (k + 1) : ℝ)) / (k + 1).factorial)) :=
  (master k hk).1

/-- **An isolated clique explains rare disconnection.** For fixed $k\ge2$, conditional on failure,
with probability tending to one there are exactly two components: a complete component on $k+1$
labels and a connected remainder. The failure probability is strictly positive for all
sufficiently large $n$.

Source: derived here from the cut enumeration in Frieze–Karoński,
[§22.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=503). -/
public theorem conditional_clique (k : ℕ) (hk : 2 ≤ k) :
    (∀ᶠ n : ℕ in atTop, 0 < 1 - KOutConnectedProb k n) ∧
    Tendsto (fun n ↦ probability k n (CliqueRemainder k) / (1 - KOutConnectedProb k n))
      atTop (𝓝 1) := by
  obtain ⟨f, g⟩ := master k hk
  have pos : 0 < leading k := by
    unfold leading
    positivity
  constructor
  · filter_upwards [f.eventually_const_lt pos] with n hn
    exact pos_of_mul_pos_right hn (by positivity)
  · have z := g.div f pos.ne'
    rw [div_self pos.ne'] at z
    apply z.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact mul_div_mul_left _ _ (by positivity)

end MathlibExt.Probability.KOutRareDisconnection
