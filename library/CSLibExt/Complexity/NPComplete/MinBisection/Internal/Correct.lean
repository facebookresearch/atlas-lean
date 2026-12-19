/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinBisectionDefs
public import CSLibExt.Computability.Complexity.Karp.CliqueVerify
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat

/-!
# Combinatorial correctness of the CLIQUE to MINIMUM BISECTION reduction

Given a CLIQUE instance `(k, n, bits)` with `bits.length = (pairs n).length` and `k ≤ n`, build an
undirected graph on `2 * M` vertices partitioned into three intervals:

* `V = [0, n)` (the original vertices),
* `C = [n, n + M_C)` (a clique of size `M_C = b + n + k + 2`),
* `D = [n + M_C, 2 * M)` (a clique of size `M_D = b + n + (n - k) + 2`),

where `b = (pairs n).length` and `M = b + 2 * n + 2`. For each pair `(i, j)` with `i < j < n`,
include `(i, j)` if `{i, j}` is an edge of `G`, and otherwise include `(j, n + i)` and `(i, n + j)`.
With cut bound `K = k * (n - k)`, neither `C` nor `D` can be split by a bisection of cut size at
most `K`, and they cannot both lie on the same side since `M_C + M_D = 2 * M - n > M`. Thus, up to
complementing the bisection, `D ⊆ S`, `C ∩ S = ∅`, and `S ∩ V` has cardinality `k`; for such a
bisection, the crossing count equals `k * (n - k)` plus twice the number of non-edges inside
`S ∩ V`, so cut size at most `k * (n - k)` holds if and only if `S ∩ V` is a `k`-clique in `G`.
-/

@[expose] public section

namespace Cslib.Complexity.MinBisection.Internal.Correct

open MetaMathlibExt BitstringEncoding Cslib.Complexity.Karp
open MetaMathlibExt.Complexity.NPComplete.MinBisection

/- Half the vertex count of the constructed MINIMUM BISECTION instance. -/
def bisectHalf (n : ℕ) : ℕ :=
  (pairs n).length + 2 * n + 2

/- Size of the first anchor clique `C`. -/
def bisectCliqueC (n k : ℕ) : ℕ :=
  (pairs n).length + n + k + 2

/- Size of the second anchor clique `D`. -/
def bisectCliqueD (n k : ℕ) : ℕ :=
  (pairs n).length + n + (n - k) + 2

/- Starting vertex index of the second anchor clique `D`. -/
def bisectLoD (n k : ℕ) : ℕ :=
  n + bisectCliqueC n k

/- Cut-size bound of the constructed MINIMUM BISECTION instance. -/
def bisectBound (n k : ℕ) : ℕ :=
  k * (n - k)

/- Edges of one row `(u, v), ..., (u, v + m - 1)` in emitter stack order (descending `v`). -/
def rowEdges (u v : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | m + 1 => rowEdges u (v + 1) m ++ [(u, v)]

/- All clique edges on the interval `[u, u + m)` in emitter stack order. -/
def cliqueEdges (u : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | m + 1 => cliqueEdges (u + 1) m ++ rowEdges u (u + 1) m

/- Edges emitted for one pair `p` of `pairs n` with adjacency bit `b`. -/
def pairEdges (n : ℕ) (p : ℕ × ℕ) (b : Bool) : List (ℕ × ℕ) :=
  if b then [p] else [(p.2, n + p.1), (p.1, n + p.2)]

/- Edges contributed by the input graph `G` and its balancing edges to `C`. -/
def graphEdges (n : ℕ) (bits : List Bool) : List (ℕ × ℕ) :=
  ((pairs n).zip bits).flatMap fun pb => pairEdges n pb.1 pb.2

/- Full edge list of the constructed MINIMUM BISECTION instance. -/
def bisectEdges (n k : ℕ) (bits : List Bool) : List (ℕ × ℕ) :=
  graphEdges n bits ++ cliqueEdges n (bisectCliqueC n k) ++
    cliqueEdges (bisectLoD n k) (bisectCliqueD n k)

/- Constructed MINIMUM BISECTION instance for a valid CLIQUE instance with `k ≤ n`. -/
def bisectInstance (n k : ℕ) (bits : List Bool) : MinBisectionInstance :=
  (2 * bisectHalf n, bisectEdges n k bits, bisectBound n k)

/- Total reduction map on bit strings; malformed inputs and `k > n` map to the empty string. -/
def cliqueToMinBisection (x : List Bool) : List Bool :=
  match decodeKG x with
  | some (k, n, bits) =>
    if bits.length = (pairs n).length ∧ k ≤ n then
      bitEncode (bisectInstance n k bits)
    else []
  | none => []

public theorem bitEncode_list_append (xs ys : List (ℕ × ℕ)) :
    bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
  change (((xs ++ ys).map bitEncode).map delimit).flatten = _
  rw [List.map_append, List.map_append, List.flatten_append]
  rfl

public theorem bisectLoD_add_D {n k : ℕ} (hk : k ≤ n) :
    bisectLoD n k + bisectCliqueD n k = 2 * bisectHalf n := by
  unfold bisectLoD bisectCliqueC bisectCliqueD bisectHalf
  omega

public theorem bisectBound_le_pairs {n k : ℕ} (hk : k ≤ n) :
    bisectBound n k ≤ (pairs n).length := by
  unfold bisectBound
  rw [length_pairs]
  rcases n with _ | _ | n
  · have : k = 0 := by omega
    subst this; simp
  · have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl <;> simp
  · have h1 : 4 * (k * (n + 2 - k)) ≤ (n + 2) * (n + 2) := by
      zify [hk]
      nlinarith [sq_nonneg ((2 * k : ℤ) - (n + 2 : ℤ))]
    have h2 : (n + 2) * (n + 2) ≤ 2 * ((n + 2) * (n + 1)) := by nlinarith
    have h3 : 2 * (k * (n + 2 - k)) ≤ (n + 2) * (n + 1) := by omega
    have h4 : (n + 1 + 1) * (n + 1 + 1 - 1) = (n + 2) * (n + 1) := by congr 1
    have h5 : k * (n + 1 + 1 - k) = k * (n + 2 - k) := rfl
    rw [h4, h5]
    omega

/-! ### Membership, bounds, and `Nodup` for `rowEdges`, `cliqueEdges`, `graphEdges` -/

private theorem mem_rowEdges {u v m : ℕ} {e : ℕ × ℕ} :
    e ∈ rowEdges u v m ↔ e.1 = u ∧ v ≤ e.2 ∧ e.2 < v + m := by
  induction m generalizing v with
  | zero => simp [rowEdges]
  | succ m ih =>
    simp only [rowEdges, List.mem_append, List.mem_singleton, ih]
    rcases e with ⟨a, b⟩
    simp only [Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, h1, h2⟩ | ⟨rfl, rfl⟩) <;> omega
    · rintro ⟨rfl, h1, h2⟩
      by_cases hb : b = v
      · exact Or.inr ⟨rfl, hb⟩
      · exact Or.inl ⟨rfl, by omega, by omega⟩

private theorem rowEdges_nodup (u v m : ℕ) : (rowEdges u v m).Nodup := by
  induction m generalizing v with
  | zero => simp [rowEdges]
  | succ m ih =>
    rw [rowEdges, List.nodup_append]
    refine ⟨ih (v + 1), List.nodup_singleton _, fun e he f hf => ?_⟩
    obtain ⟨h1, h2, _⟩ := mem_rowEdges.mp he
    rw [List.mem_singleton.mp hf]
    intro h
    rw [h] at h2
    omega

private theorem mem_cliqueEdges {u m : ℕ} {e : ℕ × ℕ} :
    e ∈ cliqueEdges u m ↔ u ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < u + m := by
  induction m generalizing u with
  | zero => simp [cliqueEdges]; omega
  | succ m ih =>
    simp only [cliqueEdges, List.mem_append, ih, mem_rowEdges]
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;> omega
    · rintro ⟨h1, h2, h3⟩
      by_cases hu : e.1 = u
      · exact Or.inr ⟨hu, by omega, by omega⟩
      · exact Or.inl ⟨by omega, h2, by omega⟩

private theorem cliqueEdges_nodup (u m : ℕ) : (cliqueEdges u m).Nodup := by
  induction m generalizing u with
  | zero => simp [cliqueEdges]
  | succ m ih =>
    rw [cliqueEdges, List.nodup_append]
    refine ⟨ih (u + 1), rowEdges_nodup u (u + 1) m, fun e he f hf h => ?_⟩
    subst h
    have h1 := (mem_cliqueEdges.mp he).1
    have h2 := (mem_rowEdges.mp hf).1
    omega

private theorem mem_pairEdges {n : ℕ} {p : ℕ × ℕ} {b : Bool} {e : ℕ × ℕ} :
    e ∈ pairEdges n p b ↔
      (b = true ∧ e = p) ∨ (b = false ∧ (e = (p.2, n + p.1) ∨ e = (p.1, n + p.2))) := by
  cases b <;> simp [pairEdges]

private theorem graphEdges_bounds {n : ℕ} {bits : List Bool} {e : ℕ × ℕ}
    (he : e ∈ graphEdges n bits) : e.1 < n ∧ e.1 < e.2 ∧ e.2 < 2 * n := by
  obtain ⟨⟨⟨u, v⟩, b⟩, hmem, hpe⟩ := List.mem_flatMap.mp he
  have hp : u < v ∧ v < n := mem_pairs.mp (List.of_mem_zip hmem).1
  rcases mem_pairEdges.mp hpe with ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩ <;> dsimp only <;> omega

private theorem pairEdges_nodup {n : ℕ} {p : ℕ × ℕ} (hp : p.1 < p.2) (b : Bool) :
    (pairEdges n p b).Nodup := by
  cases b with
  | true => simp [pairEdges]
  | false =>
    simp only [pairEdges, Bool.false_eq_true, ↓reduceIte, List.nodup_cons, List.mem_singleton,
      List.nodup_nil, and_true, List.not_mem_nil, not_false_eq_true]
    intro h
    have := congrArg Prod.fst h
    omega

private theorem graphEdges_nodup {n : ℕ} {bits : List Bool}
    (hb : bits.length = (pairs n).length) : (graphEdges n bits).Nodup := by
  unfold graphEdges
  rw [List.nodup_flatMap]
  refine ⟨fun pb hpb => pairEdges_nodup (mem_pairs.mp (List.of_mem_zip hpb).1).1 pb.2, ?_⟩
  have hfst : (((pairs n).zip bits).map Prod.fst).Nodup := by
    rw [List.map_fst_zip (by omega)]; exact pairs_nodup n
  refine (List.pairwise_map.mp hfst).imp_of_mem fun {x y} hx hy hne => ?_
  rcases x with ⟨⟨x1, x2⟩, bx⟩
  rcases y with ⟨⟨y1, y2⟩, by_⟩
  have hpx : x1 < x2 ∧ x2 < n := mem_pairs.mp (List.of_mem_zip hx).1
  have hpy : y1 < y2 ∧ y2 < n := mem_pairs.mp (List.of_mem_zip hy).1
  intro e hex hey
  rcases mem_pairEdges.mp hex with ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩ <;>
    rcases mem_pairEdges.mp hey with ⟨_, heq⟩ | ⟨_, heq | heq⟩ <;>
    simp only [Prod.mk.injEq] at heq
  · exact hne (by dsimp only; exact Prod.ext heq.1 heq.2)
  · omega
  · omega
  · omega
  · exact hne (by dsimp only; exact Prod.ext (by omega) heq.1)
  · omega
  · omega
  · omega
  · exact hne (by dsimp only; exact Prod.ext heq.1 (by omega))

public theorem bisectEdges_bounds {n k : ℕ} (hk : k ≤ n) (bits : List Bool) {e : ℕ × ℕ}
    (he : e ∈ bisectEdges n k bits) : e.1 < e.2 ∧ e.2 < 2 * bisectHalf n := by
  unfold bisectEdges at he
  simp only [List.mem_append] at he
  have hlo : bisectLoD n k + bisectCliqueD n k = 2 * bisectHalf n := bisectLoD_add_D hk
  have hc : n + bisectCliqueC n k = bisectLoD n k := rfl
  have h2n : 2 * n ≤ 2 * bisectHalf n := by unfold bisectHalf; omega
  rcases he with (h | h) | h
  · have hb := graphEdges_bounds h
    exact ⟨hb.2.1, lt_of_lt_of_le hb.2.2 h2n⟩
  · have hb := mem_cliqueEdges.mp h
    exact ⟨hb.2.1, by omega⟩
  · have hb := mem_cliqueEdges.mp h
    exact ⟨hb.2.1, by omega⟩

private theorem bisectEdges_nodup {n k : ℕ} {bits : List Bool}
    (hb : bits.length = (pairs n).length) : (bisectEdges n k bits).Nodup := by
  unfold bisectEdges
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨graphEdges_nodup hb, cliqueEdges_nodup n (bisectCliqueC n k), ?_⟩,
    cliqueEdges_nodup (bisectLoD n k) (bisectCliqueD n k), ?_⟩
  · intro e he f hf h; subst h
    have h1 := (graphEdges_bounds he).1; have h2 := (mem_cliqueEdges.mp hf).1; omega
  · intro e he f hf h; subst h
    have h2 := (mem_cliqueEdges.mp hf).1
    rcases List.mem_append.mp he with h1 | h1
    · have hb := graphEdges_bounds h1; unfold bisectLoD at h2; omega
    · have hb := mem_cliqueEdges.mp h1
      have : n + bisectCliqueC n k = bisectLoD n k := rfl; omega

private theorem wellFormed_bisectInstance {n k : ℕ} {bits : List Bool}
    (hb : bits.length = (pairs n).length) (hk : k ≤ n) :
    WellFormed (bisectInstance n k bits) := by
  refine ⟨Nat.mul_mod_right 2 _, bisectEdges_nodup hb, fun e he => ?_⟩
  have hbd := bisectEdges_bounds hk bits he
  exact ⟨hbd.1.trans hbd.2, hbd.2, hbd.1.ne,
    fun hr => hbd.1.not_gt (bisectEdges_bounds hk bits hr).1⟩

/-! ### Crossing counts and feasibility equivalence -/

private def crosses (S : Finset ℕ) (e : ℕ × ℕ) : Bool :=
  decide ((e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S))

private theorem crosses_eq_true (S : Finset ℕ) (e : ℕ × ℕ) :
    crosses S e = true ↔ (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S) := by
  simp [crosses]

private theorem no_cut_iff_filter_le (es : List (ℕ × ℕ)) (S : Finset ℕ) (K : ℕ) :
    (¬ ∃ cut : List (ℕ × ℕ), cut.Sublist es ∧ cut.length = K + 1 ∧
      ∀ e ∈ cut, (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S)) ↔
      (es.filter (crosses S)).length ≤ K := by
  constructor
  · intro hno
    by_contra hgt
    push Not at hgt
    let cut := (es.filter (crosses S)).take (K + 1)
    apply hno
    refine ⟨cut, (List.take_sublist _ _).trans List.filter_sublist, ?_, ?_⟩
    · simp only [cut, List.length_take]
      omega
    · intro e he
      have hm := List.mem_of_mem_take he
      exact (crosses_eq_true S e).mp (List.mem_filter.mp hm).2
  · rintro hle ⟨cut, hsub, hlen, hcr⟩
    have hfilt : cut.Sublist (es.filter (crosses S)) := by
      have hself : cut.filter (crosses S) = cut :=
        List.filter_eq_self.mpr fun e he => (crosses_eq_true S e).mpr (hcr e he)
      rw [← hself]
      exact hsub.filter (crosses S)
    have := hfilt.length_le
    omega

private theorem crosses_sdiff {N : ℕ} {S : Finset ℕ} {e : ℕ × ℕ}
    (h1 : e.1 < N) (h2 : e.2 < N) :
    crosses (Finset.range N \ S) e = crosses S e := by
  rw [Bool.eq_iff_iff, crosses_eq_true, crosses_eq_true]
  simp [Finset.mem_sdiff, Finset.mem_range, h1, h2]
  tauto

/- Counting pairs `(u, v)` with `a ≤ u < v < a + m` that cross `S`. -/
private theorem card_crossing_pairs (S : Finset ℕ) (a m : ℕ) (es : List (ℕ × ℕ))
    (hnd : es.Nodup) (hmem : ∀ e, e ∈ es ↔ a ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < a + m) :
    (es.filter (crosses S)).length =
      (S ∩ Finset.Ico a (a + m)).card * (m - (S ∩ Finset.Ico a (a + m)).card) := by
  let I := Finset.Ico a (a + m)
  let A := S ∩ I
  let B := I \ S
  have hB : B.card = m - A.card := by
    have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun x hx hy =>
      (Finset.mem_sdiff.mp hy).2 (Finset.mem_inter.mp hx).1
    have hunion : A ∪ B = I := by
      ext x; simp only [A, B, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hcard : A.card + B.card = I.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hI : I.card = m := by simp [I]
    omega
  rw [← hB, ← Finset.card_product]
  rw [← List.toFinset_card_of_nodup (hnd.filter (crosses S))]
  symm
  refine Finset.card_bij (fun p _ => (min p.1 p.2, max p.1 p.2)) ?_ ?_ ?_
  · rintro ⟨u, v⟩ hp
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp hp
    obtain ⟨huS, huI⟩ := Finset.mem_inter.mp hu
    obtain ⟨hvI, hvS⟩ := Finset.mem_sdiff.mp hv
    have hne : u ≠ v := fun h => hvS (h ▸ huS)
    have hlt : min u v < max u v := by rcases lt_or_gt_of_ne hne with h | h <;> simp [h]
    have huB := Finset.mem_Ico.mp huI
    have hvB := Finset.mem_Ico.mp hvI
    rw [List.mem_toFinset, List.mem_filter]
    refine ⟨(hmem _).mpr ⟨le_min huB.1 hvB.1, hlt, max_lt huB.2 hvB.2⟩,
      (crosses_eq_true _ _).mpr ?_⟩
    rcases lt_or_gt_of_ne hne with h | h
    · left; simpa [min_eq_left h.le, max_eq_right h.le] using ⟨huS, hvS⟩
    · right; simpa [min_eq_right h.le, max_eq_left h.le] using ⟨hvS, huS⟩
  · rintro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ heq
    obtain ⟨hu₁, hv₁⟩ := Finset.mem_product.mp hp₁
    obtain ⟨hu₂, hv₂⟩ := Finset.mem_product.mp hp₂
    have hu₁S : u₁ ∈ S := (Finset.mem_inter.mp hu₁).1
    have hv₁S : v₁ ∉ S := (Finset.mem_sdiff.mp hv₁).2
    have hu₂S : u₂ ∈ S := (Finset.mem_inter.mp hu₂).1
    have hv₂S : v₂ ∉ S := (Finset.mem_sdiff.mp hv₂).2
    have hmin := congrArg Prod.fst heq
    have hmax := congrArg Prod.snd heq
    rcases le_total u₁ v₁ with h1 | h1 <;> rcases le_total u₂ v₂ with h2 | h2
    · simp only [min_eq_left h1, max_eq_right h1, min_eq_left h2, max_eq_right h2] at hmin hmax
      exact Prod.ext hmin hmax
    · simp only [min_eq_left h1, max_eq_right h1, min_eq_right h2, max_eq_left h2] at hmin hmax
      exact False.elim (hv₂S (hmin ▸ hu₁S))
    · simp only [min_eq_right h1, max_eq_left h1, min_eq_left h2, max_eq_right h2] at hmin hmax
      exact False.elim (hv₁S (hmin.symm ▸ hu₂S))
    · simp only [min_eq_right h1, max_eq_left h1, min_eq_right h2, max_eq_left h2] at hmin hmax
      exact Prod.ext hmax hmin
  · rintro ⟨x, y⟩ hxy
    rw [List.mem_toFinset, List.mem_filter] at hxy
    obtain ⟨h1, h2, h3⟩ := (hmem (x, y)).mp hxy.1
    rcases (crosses_eq_true S (x, y)).mp hxy.2 with ⟨hxS, hyS⟩ | ⟨hxS, hyS⟩
    · refine ⟨(x, y), Finset.mem_product.mpr
        ⟨Finset.mem_inter.mpr ⟨hxS, Finset.mem_Ico.mpr ⟨h1, h2.trans h3⟩⟩,
         Finset.mem_sdiff.mpr ⟨Finset.mem_Ico.mpr ⟨h1.trans h2.le, h3⟩, hyS⟩⟩, ?_⟩
      simp [min_eq_left h2.le, max_eq_right h2.le]
    · refine ⟨(y, x), Finset.mem_product.mpr
        ⟨Finset.mem_inter.mpr ⟨hyS, Finset.mem_Ico.mpr ⟨h1.trans h2.le, h3⟩⟩,
         Finset.mem_sdiff.mpr ⟨Finset.mem_Ico.mpr ⟨h1, h2.trans h3⟩, hxS⟩⟩, ?_⟩
      simp [min_eq_right h2.le, max_eq_left h2.le]

private theorem cliqueEdges_crossings (S : Finset ℕ) (a m : ℕ) :
    ((cliqueEdges a m).filter (crosses S)).length =
      (S ∩ Finset.Ico a (a + m)).card * (m - (S ∩ Finset.Ico a (a + m)).card) :=
  card_crossing_pairs S a m (cliqueEdges a m) (cliqueEdges_nodup a m) (fun _ => mem_cliqueEdges)

private theorem pairs_crossings (S : Finset ℕ) (n : ℕ) :
    ((pairs n).filter (crosses S)).length =
      (S ∩ Finset.Ico 0 n).card * (n - (S ∩ Finset.Ico 0 n).card) := by
  simpa using card_crossing_pairs S 0 n (pairs n) (pairs_nodup n) (fun e => by
    rcases e with ⟨u, v⟩
    simp [mem_pairs])

private theorem pairEdges_crossings {n : ℕ} {S : Finset ℕ}
    (hC : ∀ v, n ≤ v → v < 2 * n → v ∉ S) {p : ℕ × ℕ} (hp : p.1 < p.2 ∧ p.2 < n) (b : Bool) :
    ((pairEdges n p b).filter (crosses S)).length =
      (if crosses S p then 1 else 0) + (if p.1 ∈ S ∧ p.2 ∈ S ∧ b = false then 2 else 0) := by
  have hnp1 : n + p.1 ∉ S := hC (n + p.1) (by omega) (by omega)
  have hnp2 : n + p.2 ∉ S := hC (n + p.2) (by omega) (by omega)
  cases b <;> by_cases h1 : p.1 ∈ S <;> by_cases h2 : p.2 ∈ S <;>
    simp [pairEdges, crosses, h1, h2, hnp1, hnp2]

public theorem rowEdges_length (u v m : ℕ) : (rowEdges u v m).length = m := by
  induction m generalizing v with
  | zero => rfl
  | succ m ih => simp [rowEdges, ih]

public theorem cliqueEdges_length_le (u m : ℕ) : (cliqueEdges u m).length ≤ m * m := by
  induction m generalizing u with
  | zero => simp [cliqueEdges]
  | succ m ih =>
    rw [cliqueEdges, List.length_append, rowEdges_length]
    have h := ih (u + 1)
    nlinarith

public theorem graphEdges_length_le (n : ℕ) (bits : List Bool) :
    (graphEdges n bits).length ≤ 2 * bits.length := by
  unfold graphEdges
  have h : ∀ l : List ((ℕ × ℕ) × Bool),
      (l.flatMap fun pb => pairEdges n pb.1 pb.2).length ≤ 2 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons pb l ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have hp : (pairEdges n pb.1 pb.2).length ≤ 2 := by cases pb.2 <;> simp [pairEdges]
      omega
  exact (h _).trans (by simp [List.length_zip])

private theorem graphEdges_crossings {n : ℕ} {bits : List Bool}
    (hb : bits.length = (pairs n).length) {S : Finset ℕ}
    (hC : ∀ v, n ≤ v → v < 2 * n → v ∉ S) :
    ((graphEdges n bits).filter (crosses S)).length =
      (S ∩ Finset.Ico 0 n).card * (n - (S ∩ Finset.Ico 0 n).card) +
        2 * (((pairs n).zip bits).filter
          (fun pb => decide (pb.1.1 ∈ S ∧ pb.1.2 ∈ S ∧ pb.2 = false))).length := by
  rw [← pairs_crossings S n]
  have hmap : ((pairs n).zip bits).map Prod.fst = pairs n := List.map_fst_zip (by omega)
  have hmain : ∀ l : List ((ℕ × ℕ) × Bool),
      (∀ pb ∈ l, pb.1.1 < pb.1.2 ∧ pb.1.2 < n) →
      ((l.flatMap fun pb => pairEdges n pb.1 pb.2).filter (crosses S)).length =
        ((l.map Prod.fst).filter (crosses S)).length +
          2 * (l.filter
            (fun pb => decide (pb.1.1 ∈ S ∧ pb.1.2 ∈ S ∧ pb.2 = false))).length := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons pb l ih =>
      intro hl
      have hpb := hl pb (by simp)
      have htail := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
      simp only [List.flatMap_cons, List.filter_append, List.length_append, List.map_cons,
        List.filter_cons, htail]
      rw [pairEdges_crossings hC hpb pb.2]
      by_cases hcr : crosses S pb.1 = true <;>
        by_cases hbad : pb.1.1 ∈ S ∧ pb.1.2 ∈ S ∧ pb.2 = false <;>
        simp [hcr, hbad] <;> omega
  rw [graphEdges, hmain _ (fun pb hpb => mem_pairs.mp (List.of_mem_zip hpb).1), hmap]

private theorem exists_natClique_iff (n k : ℕ) (bits : List Bool) :
    (∃ s, (toGraph n bits).IsNClique k s) ↔
      ∃ S : Finset ℕ, (∀ v ∈ S, v < n) ∧ S.card = k ∧
        ∀ u ∈ S, ∀ v ∈ S, u < v → adjBits n bits u v = true := by
  classical
  let em : Fin n ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s.map em, fun v hv => by obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hv; exact u.isLt,
      by simpa using hs.card_eq, fun u hu v hv huv => ?_⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hv
    exact (hs.isClique ha hb (fun h => huv.ne (congrArg em h))).2
  · rintro ⟨S, hS, hc, h⟩
    let s := S.preimage (Fin.val : Fin n → ℕ) Fin.val_injective.injOn
    have hsS : (S : Set ℕ) ⊆ Set.range (Fin.val : Fin n → ℕ) := fun v hv => ⟨⟨v, hS v hv⟩, rfl⟩
    refine ⟨s, ?_⟩
    rw [SimpleGraph.isNClique_iff]
    refine ⟨fun a ha b hb hab => ⟨hab, ?_⟩, ?_⟩
    · rcases lt_or_gt_of_ne (fun h' => hab (Fin.ext h')) with hl | hl
      · exact h _ (Finset.mem_preimage.mp ha) _ (Finset.mem_preimage.mp hb) hl
      · rw [adjBits_comm]
        exact h _ (Finset.mem_preimage.mp hb) _ (Finset.mem_preimage.mp ha) hl
    · simpa only [s, Finset.card_preimage, Finset.filter_true_of_mem (fun v hv => hsS hv)] using hc

private theorem adjBits_of_mem_zip {n u v : ℕ} {bits : List Bool} {b : Bool}
    (hb : bits.length = (pairs n).length) (huv : u < v)
    (hmem : ((u, v), b) ∈ (pairs n).zip bits) : adjBits n bits u v = b := by
  have hkeys : ((pairs n).zip bits).map Prod.fst = pairs n := List.map_fst_zip (by omega)
  rw [adjBits, min_eq_left huv.le, max_eq_right huv.le,
    KGVerify.lookup_of_mem (by rw [hkeys]; exact pairs_nodup n) hmem]
  rfl

private theorem card_split_three {S : Finset ℕ} {n mC mD : ℕ}
    (hS : ∀ v ∈ S, v < n + mC + mD) :
    S.card = (S ∩ Finset.Ico 0 n).card + (S ∩ Finset.Ico n (n + mC)).card +
      (S ∩ Finset.Ico (n + mC) (n + mC + mD)).card := by
  have hd12 : Disjoint (S ∩ Finset.Ico 0 n) (S ∩ Finset.Ico n (n + mC)) :=
    Finset.disjoint_left.mpr fun x h1 h2 => by
      have := (Finset.mem_Ico.mp (Finset.mem_inter.mp h1).2).2
      have := (Finset.mem_Ico.mp (Finset.mem_inter.mp h2).2).1; omega
  have hd123 : Disjoint ((S ∩ Finset.Ico 0 n) ∪ (S ∩ Finset.Ico n (n + mC)))
      (S ∩ Finset.Ico (n + mC) (n + mC + mD)) :=
    Finset.disjoint_left.mpr fun x h1 h2 => by
      have h3 := (Finset.mem_Ico.mp (Finset.mem_inter.mp h2).2).1
      rcases Finset.mem_union.mp h1 with h | h <;>
        have := (Finset.mem_Ico.mp (Finset.mem_inter.mp h).2).2 <;> omega
  have hu : ((S ∩ Finset.Ico 0 n) ∪ (S ∩ Finset.Ico n (n + mC))) ∪
      (S ∩ Finset.Ico (n + mC) (n + mC + mD)) = S := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_Ico]
    refine ⟨fun h => by rcases h with (⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩ <;> exact hx, fun hx => ?_⟩
    have hlt := hS x hx
    by_cases h1 : x < n
    · exact Or.inl (Or.inl ⟨hx, Nat.zero_le _, h1⟩)
    · by_cases h2 : x < n + mC
      · exact Or.inl (Or.inr ⟨hx, by omega, h2⟩)
      · exact Or.inr ⟨hx, by omega, hlt⟩
  rw [← Finset.card_union_of_disjoint hd12, ← Finset.card_union_of_disjoint hd123, hu]

private theorem clique_of_oriented_bisection {n k : ℕ} {bits : List Bool}
    (hb : bits.length = (pairs n).length) (hk : k ≤ n)
    {S : Finset ℕ} (hSn : ∀ v ∈ S, v < 2 * bisectHalf n) (hSc : S.card = bisectHalf n)
    (hcut : ((bisectEdges n k bits).filter (crosses S)).length ≤ bisectBound n k)
    (hC0 : (S ∩ Finset.Ico n (n + bisectCliqueC n k)).card = 0)
    (hDfull : (S ∩ Finset.Ico (bisectLoD n k) (bisectLoD n k + bisectCliqueD n k)).card =
      bisectCliqueD n k) :
    ∃ SV : Finset ℕ, (∀ v ∈ SV, v < n) ∧ SV.card = k ∧
      ∀ u ∈ SV, ∀ v ∈ SV, u < v → adjBits n bits u v = true := by
  have hlo := bisectLoD_add_D hk
  have hsplit := card_split_three (S := S) (n := n) (mC := bisectCliqueC n k)
    (mD := bisectCliqueD n k) (fun v hv => by have := hSn v hv; unfold bisectLoD at hlo; omega)
  change S.card = (S ∩ Finset.Ico 0 n).card + (S ∩ Finset.Ico n (n + bisectCliqueC n k)).card +
    (S ∩ Finset.Ico (bisectLoD n k) (bisectLoD n k + bisectCliqueD n k)).card at hsplit
  have hSVcard : (S ∩ Finset.Ico 0 n).card = k := by
    have hDlen : bisectCliqueD n k = (pairs n).length + n + (n - k) + 2 := rfl
    have hHlen : bisectHalf n = (pairs n).length + 2 * n + 2 := rfl; omega
  have hCempty : ∀ v, n ≤ v → v < 2 * n → v ∉ S := fun v hv1 hv2 hvS => by
    have hm : v ∈ S ∩ Finset.Ico n (n + bisectCliqueC n k) :=
      Finset.mem_inter.mpr ⟨hvS, Finset.mem_Ico.mpr ⟨hv1, by unfold bisectCliqueC; omega⟩⟩
    have := Finset.card_pos.mpr ⟨v, hm⟩; omega
  have hg_le : ((graphEdges n bits).filter (crosses S)).length ≤ bisectBound n k := by
    unfold bisectEdges at hcut; simp only [List.filter_append, List.length_append] at hcut; omega
  rw [graphEdges_crossings hb hCempty, hSVcard] at hg_le
  have hbad0 : (((pairs n).zip bits).filter
      (fun pb => decide (pb.1.1 ∈ S ∧ pb.1.2 ∈ S ∧ pb.2 = false))).length = 0 := by
    unfold bisectBound at hg_le; omega
  refine ⟨S ∩ Finset.Ico 0 n, fun v hv => (Finset.mem_Ico.mp (Finset.mem_inter.mp hv).2).2,
    hSVcard, fun u hu v hv huv => ?_⟩
  have hkeys : ((pairs n).zip bits).map Prod.fst = pairs n := List.map_fst_zip (by omega)
  have hm : (u, v) ∈ ((pairs n).zip bits).map Prod.fst := by
    rw [hkeys]; exact mem_pairs.mpr ⟨huv, (Finset.mem_Ico.mp (Finset.mem_inter.mp hv).2).2⟩
  obtain ⟨⟨p, b⟩, hmem, hp⟩ := List.mem_map.mp hm
  have hp' : p = (u, v) := hp; subst hp'
  rw [adjBits_of_mem_zip hb huv hmem]
  cases b with
  | true => rfl
  | false =>
    have hmemf : ((u, v), false) ∈ ((pairs n).zip bits).filter
        (fun pb => decide (pb.1.1 ∈ S ∧ pb.1.2 ∈ S ∧ pb.2 = false)) :=
      List.mem_filter.mpr ⟨hmem, by simp [(Finset.mem_inter.mp hu).1, (Finset.mem_inter.mp hv).1]⟩
    have := List.length_pos_of_mem hmemf; omega

private theorem clique_unsplit {m c K : ℕ} (hle : c ≤ m) (hK : K + 1 < m) (hcut : c * (m - c) ≤ K) :
    c = 0 ∨ c = m := by
  by_contra h
  push Not at h
  have h1 : 1 ≤ c := Nat.pos_of_ne_zero h.1
  have h2 : c + 1 ≤ m := by omega
  have hm : 1 ≤ m := by omega
  have hpred : m - 1 ≤ c * (m - c) := by zify [hle, hm]; nlinarith
  omega

/- Feasibility equivalence on valid CLIQUE instances with `k ≤ n`. -/
public theorem feasible_bisect_iff {n k : ℕ} {bits : List Bool}
    (hb : bits.length = (pairs n).length) (hk : k ≤ n) :
    MinBisectionFeasible (bisectInstance n k bits) ↔ ∃ s, (toGraph n bits).IsNClique k s := by
  rw [exists_natClique_iff]
  have hlo := bisectLoD_add_D hk
  have hKle := bisectBound_le_pairs hk
  constructor
  · rintro ⟨S, hSn, hSc, hnocut⟩
    rw [bisectInstance] at hSn hSc hnocut
    dsimp only at hSn hSc hnocut
    rw [Nat.mul_div_right _ (by decide)] at hSc
    have hcut := (no_cut_iff_filter_le _ S _).mp hnocut
    have hcut_split : ((bisectEdges n k bits).filter (crosses S)).length =
        ((graphEdges n bits).filter (crosses S)).length +
        ((cliqueEdges n (bisectCliqueC n k)).filter (crosses S)).length +
        ((cliqueEdges (bisectLoD n k) (bisectCliqueD n k)).filter (crosses S)).length := by
      unfold bisectEdges; simp only [List.filter_append, List.length_append]
    set c := (S ∩ Finset.Ico n (n + bisectCliqueC n k)).card
    set d := (S ∩ Finset.Ico (bisectLoD n k) (bisectLoD n k + bisectCliqueD n k)).card
    have hc_ext : c = 0 ∨ c = bisectCliqueC n k :=
      clique_unsplit (K := bisectBound n k)
        ((Finset.card_le_card Finset.inter_subset_right).trans (by simp))
        (by unfold bisectCliqueC; omega)
        (by rw [← cliqueEdges_crossings S n (bisectCliqueC n k)]; omega)
    have hd_ext : d = 0 ∨ d = bisectCliqueD n k :=
      clique_unsplit (K := bisectBound n k)
        ((Finset.card_le_card Finset.inter_subset_right).trans (by simp))
        (by unfold bisectCliqueD; omega)
        (by rw [← cliqueEdges_crossings S (bisectLoD n k) (bisectCliqueD n k)]; omega)
    have hsplit := card_split_three (S := S) (n := n) (mC := bisectCliqueC n k)
      (mD := bisectCliqueD n k) (fun v hv => by have := hSn v hv; unfold bisectLoD at hlo; omega)
    have hSV_le : (S ∩ Finset.Ico 0 n).card ≤ n :=
      (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
    change S.card = (S ∩ Finset.Ico 0 n).card + c + d at hsplit
    rcases hc_ext with hc0 | hcF <;> rcases hd_ext with hd0 | hdF
    · unfold bisectHalf at hSc; omega
    · exact clique_of_oriented_bisection hb hk hSn hSc hcut hc0 hdF
    · let S' := Finset.range (2 * bisectHalf n) \ S
      have hS'n : ∀ v ∈ S', v < 2 * bisectHalf n :=
        fun v hv => Finset.mem_range.mp (Finset.mem_sdiff.mp hv).1
      have hS'c : S'.card = bisectHalf n := by
        rw [Finset.card_sdiff_of_subset (fun v hv => Finset.mem_range.mpr (hSn v hv)),
          Finset.card_range, hSc]; omega
      have hS'cut : ((bisectEdges n k bits).filter (crosses S')).length ≤ bisectBound n k := by
        have hfeq : (bisectEdges n k bits).filter (crosses S') =
            (bisectEdges n k bits).filter (crosses S) :=
          List.filter_congr fun e he =>
            let eb := bisectEdges_bounds hk bits he
            crosses_sdiff (eb.1.trans eb.2) eb.2
        rwa [hfeq]
      have hC'0 : (S' ∩ Finset.Ico n (n + bisectCliqueC n k)).card = 0 := by
        have heq := Finset.eq_of_subset_of_card_le
          (Finset.inter_subset_right (s₁ := S) (s₂ := Finset.Ico n (n + bisectCliqueC n k)))
          (by simpa using hcF.ge)
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro x hx
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).1).2
          (Finset.mem_inter.mp (heq ▸ (Finset.mem_inter.mp hx).2)).1
      have hD'full : (S' ∩ Finset.Ico (bisectLoD n k)
          (bisectLoD n k + bisectCliqueD n k)).card = bisectCliqueD n k := by
        have heq : S' ∩ Finset.Ico (bisectLoD n k) (bisectLoD n k + bisectCliqueD n k) =
            Finset.Ico (bisectLoD n k) (bisectLoD n k + bisectCliqueD n k) := by
          ext x
          simp only [Finset.mem_inter, S', Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ico]
          refine ⟨fun h => h.2, fun h => ⟨⟨by omega, fun hxS => ?_⟩, h⟩⟩
          have := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxS, Finset.mem_Ico.mpr h⟩⟩
          omega
        rw [heq]; simp
      exact clique_of_oriented_bisection hb hk hS'n hS'c hS'cut hC'0 hD'full
    · unfold bisectHalf at hSc; unfold bisectCliqueC at hcF; unfold bisectCliqueD at hdF; omega
  · rintro ⟨SV, hSVn, hSVc, hcl⟩
    let D := Finset.Ico (bisectLoD n k) (bisectLoD n k + bisectCliqueD n k)
    let S := SV ∪ D
    have hdisj : Disjoint SV D := Finset.disjoint_left.mpr fun x hx hD => by
      have := hSVn x hx; have := (Finset.mem_Ico.mp hD).1; unfold bisectLoD at this; omega
    have hSn : ∀ v ∈ S, v < 2 * bisectHalf n := fun v hv => by
      rcases Finset.mem_union.mp hv with hv | hv
      · have := hSVn v hv; unfold bisectHalf; omega
      · have := (Finset.mem_Ico.mp hv).2; omega
    have hSc : S.card = (2 * bisectHalf n) / 2 := by
      rw [Finset.card_union_of_disjoint hdisj, hSVc, Nat.mul_div_right _ (by decide)]
      simp only [D, Nat.card_Ico, Nat.add_sub_cancel_left]
      unfold bisectCliqueD bisectHalf; omega
    refine ⟨S, hSn, hSc, (no_cut_iff_filter_le _ S _).mpr ?_⟩
    change ((bisectEdges n k bits).filter (crosses S)).length ≤ bisectBound n k
    unfold bisectEdges; simp only [List.filter_append, List.length_append]
    have hSC : S ∩ Finset.Ico n (n + bisectCliqueC n k) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨hxS, hxI⟩ := Finset.mem_inter.mp hx
      have := Finset.mem_Ico.mp hxI
      rcases Finset.mem_union.mp hxS with hxV | hxD
      · have := hSVn x hxV; omega
      · have := (Finset.mem_Ico.mp hxD).1; unfold bisectLoD at this; omega
    have hSD : S ∩ D = D := Finset.inter_eq_right.mpr Finset.subset_union_right
    have hSVI : S ∩ Finset.Ico 0 n = SV := by
      ext x; simp only [S, Finset.mem_inter, Finset.mem_union, Finset.mem_Ico, D]
      refine ⟨fun ⟨hx, _, _⟩ => hx.elim id fun hxD => by unfold bisectLoD at hxD; omega,
        fun hx => ⟨Or.inl hx, Nat.zero_le _, hSVn x hx⟩⟩
    have hCempty : ∀ v, n ≤ v → v < 2 * n → v ∉ S := fun v hv1 hv2 hvS => by
      have hm : v ∈ S ∩ Finset.Ico n (n + bisectCliqueC n k) :=
        Finset.mem_inter.mpr ⟨hvS, Finset.mem_Ico.mpr ⟨hv1, by unfold bisectCliqueC; omega⟩⟩
      exact Finset.notMem_empty v (hSC ▸ hm)
    rw [cliqueEdges_crossings S n (bisectCliqueC n k), hSC, Finset.card_empty, Nat.zero_mul,
      cliqueEdges_crossings S (bisectLoD n k) (bisectCliqueD n k)]
    change ((graphEdges n bits).filter (crosses S)).length + 0 +
      (S ∩ D).card * (bisectCliqueD n k - (S ∩ D).card) ≤ bisectBound n k
    rw [hSD, show D.card = bisectCliqueD n k by simp [D], Nat.sub_self, Nat.mul_zero,
      Nat.add_zero, graphEdges_crossings hb hCempty, hSVI, hSVc]
    have hbad : (((pairs n).zip bits).filter
        (fun pb => decide (pb.1.1 ∈ S ∧ pb.1.2 ∈ S ∧ pb.2 = false))) = [] := by
      rw [List.filter_eq_nil_iff]
      rintro ⟨⟨u, v⟩, b⟩ hmem
      simp only [decide_eq_true_eq, not_and]
      intro huS hvS hbF
      have hp := mem_pairs.mp (List.of_mem_zip hmem).1
      have huV : u ∈ SV :=
        hSVI ▸ Finset.mem_inter.mpr ⟨huS, Finset.mem_Ico.mpr ⟨Nat.zero_le _, hp.1.trans hp.2⟩⟩
      have hvV : v ∈ SV :=
        hSVI ▸ Finset.mem_inter.mpr ⟨hvS, Finset.mem_Ico.mpr ⟨Nat.zero_le _, hp.2⟩⟩
      have hadj := hcl u huV v hvV hp.1
      rw [adjBits_of_mem_zip hb hp.1 hmem, hbF] at hadj
      exact Bool.false_ne_true hadj
    rw [hbad]; simp [bisectBound]

/- Total decision preservation on every bit string, including malformed inputs and `k > n`. -/
public theorem cliqueDec_eq_minBisectionDec (x : List Bool) :
    cliqueDec x = minBisectionDec (cliqueToMinBisection x) := by
  have hfalse : minBisectionDec [] = false := rfl
  cases hx : decodeKG x with
  | none =>
    rw [cliqueToMinBisection, hx, hfalse]
    exact kgDec_of_decodeKG_eq_none hx
  | some v =>
    obtain ⟨k, n, bits⟩ := v
    rw [cliqueToMinBisection, hx]
    rw [decodeKG_eq_some_iff] at hx
    subst x
    apply Bool.eq_iff_iff.mpr
    change kgDec _ _ = true ↔ _
    rw [kgDec_encodeKG_eq_true]
    by_cases h : bits.length = (pairs n).length ∧ k ≤ n
    · simp only [h.1, h.2, and_self, ite_true, true_and, minBisectionDec, bitDecode_bitEncode,
        decide_eq_true_eq]
      exact (feasible_bisect_iff h.1 h.2).symm.trans
        (and_iff_right (wellFormed_bisectInstance h.1 h.2)).symm
    · simp only [h, ite_false, hfalse, Bool.false_eq_true, iff_false, not_and]
      intro hbits ⟨s, hs⟩
      have hcard : s.card ≤ n := by
        simpa using Finset.card_le_univ s
      exact h ⟨hbits, hs.card_eq ▸ hcard⟩

end Cslib.Complexity.MinBisection.Internal.Correct
