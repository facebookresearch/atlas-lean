/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.VertexRankingDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.VertexRankingCliquePartition
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.Finset.Fin
import Mathlib.Tactic.Linarith

/-!
# SAT reduces to VERTEX RANKING

Use the CLIQUE instance on `n` vertices with target `k` from `Karp.reduceClique`. Put `p = n + 1`
and `r = p + k²`. Make two cliques:

* `r + k` vertices on the left, starting with the `n` input vertices;
* `p` padding vertices and then `n²` ordered pairs of input vertices on the right.

A right padding vertex has no cross edges. A pair `(u,v)` has cross edges to its endpoints,
and to **all** left vertices if `u < v` and the input edge is missing. Ask to save `r` colors
compared to giving every vertex its own color. By the two-clique characterization this means
leaving two sets of size `r` with no edge between them. Omitting a `k`-clique on the left
frees its whole square on the right. Conversely, at most `k` input vertices are omitted on
the left, and at least `k²` pairs are required, so the square must be full. The padding keeps
the color budget positive even for the empty graph. This reduction is derived here.

The two unary input fields bound the number of vertices quadratically. The bit-string map
enumerates increasing pairs of output labels and tests the cross-edge rule by bounded loops.
It needs to simulate only valid CLIQUE encodings: the SAT reduction already maps a failure
to decode to a valid no-instance.
-/

/-
Background credits retained from the problem statement, not used for the construction:

* H. L. Bodlaender, J. S. Deogun, K. Jansen, T. Kloks, D. Kratsch, H. Müller and Zs. Tuza,
  *Rankings of graphs*, SIAM Journal on Discrete Mathematics 11(1) (1998), 168–181,
  doi:10.1137/S0895480195282550 (not read; unverified).
* A. Pothen, *The complexity of optimal elimination trees*, Technical Report CS-88-13,
  Department of Computer Science, Pennsylvania State University (1988) (not read; unverified).
* I. Karpas, O. Neiman and S. Smorodinsky, *On vertex rankings of graphs and its relatives*,
  Discrete Mathematics 338(8) (2015), 1460–1467, doi:10.1016/j.disc.2015.03.008,
  arXiv:1609.06111 (definition, Section 1) (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.VertexRanking

open GraphColoring (GraphColoringInstance Graph)
open BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize)

private abbrev Word := List Bool
private abbrev Relation := ℕ → ℕ → Bool

/-! ### Encoding two cliques, given the missing cross edges -/

private def includePair (l : ℕ) (gap : Relation) (x y : ℕ) : Bool :=
  decide (x < y) && !(decide (x < l) && !decide (y < l) && gap x y)

private def instanceOf (N l K : ℕ) (gap : Relation) : GraphColoringInstance :=
  (N, (List.range N ×ˢ List.range N).filter (fun e => includePair l gap e.1 e.2), K)

private theorem mem_list {N l K x y : ℕ} {gap : Relation} :
    (x, y) ∈ (instanceOf N l K gap).2.1 ↔
      x < N ∧ y < N ∧ x < y ∧ (x < l → l ≤ y → gap x y = false) := by
  simp [instanceOf, List.mem_product, includePair, and_assoc]
  grind

private theorem wf {N l K : ℕ} (gap : Relation) (hp : 0 < K) (hk : K ≤ N) :
    WellFormed (instanceOf N l K gap) := by
  refine ⟨⟨(List.nodup_range.product List.nodup_range).filter _, ?_⟩, hp, hk⟩
  rintro ⟨x, y⟩ h
  obtain ⟨hx, hy, hxy, -⟩ := mem_list.mp h
  exact ⟨hx, hy, hxy.ne, fun h' => hxy.not_gt (mem_list.mp h').2.2.1⟩

private theorem partition_iff {N l K r : ℕ} (hl : l ≤ N) (hs : K + r = N) (gap : Relation) :
    VertexRankingFeasible (instanceOf N l K gap) ↔
      ∃ A ⊆ Finset.range l, ∃ B ⊆ Finset.Ico l N,
        A.card = r ∧ B.card = r ∧ ∀ x ∈ A, ∀ y ∈ B, gap x y = true := by
  let G : SimpleGraph (Fin N) := Graph (instanceOf N l K gap)
  let L := Finset.univ.filter fun x : Fin N => x.val < l
  have left (x : Fin N) : x ∈ L ↔ x.val < l := by simp [L]
  have right (x : Fin N) : x ∈ Lᶜ ↔ l ≤ x.val := by simp [left]
  have adj (x y : Fin N) (h : x.val < y.val) :
      G.Adj x y ↔ (x.val < l → l ≤ y.val → gap x.val y.val = false) := by
    change x ≠ y ∧ ((x.val, y.val) ∈ (instanceOf N l K gap).2.1 ∨
      (y.val, x.val) ∈ (instanceOf N l K gap).2.1) ↔ _
    simp [mem_list, x.isLt, y.isLt, h, h.not_gt, show x ≠ y from fun e => h.ne (congrArg Fin.val e)]
  have same {x y : Fin N} (h : x ≠ y) (hsame : x.val < l ↔ y.val < l) : G.Adj x y := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with hxy | hxy
    · exact (adj x y hxy).mpr fun hx hy => ((hsame.mp hx).not_ge hy).elim
    · exact ((adj y x hxy).mpr fun hy hx => ((hsame.mpr hy).not_ge hx).elim).symm
  have hL : G.IsClique L := fun x hx y hy h =>
    same h (iff_of_true ((left x).mp hx) ((left y).mp hy))
  have hR : G.IsClique (Lᶜ : Finset (Fin N)) := fun x hx y hy h =>
    same h (iff_of_false (not_lt.mpr ((right x).mp hx)) (not_lt.mpr ((right y).mp hy)))
  have cross (x y : Fin N) (hx : x.val < l) (hy : l ≤ y.val) :
      ¬G.Adj x y ↔ gap x.val y.val = true := by simp [adj x y (hx.trans_le hy), hx, hy]
  change (∃ c : Fin N → Fin K, IsVertexRanking G c) ↔ _
  rw [exists_vertexRanking_iff_of_clique_partition hL hR (r := r) (by simpa using hs)]
  constructor
  · rintro ⟨A, ha, B, hb, ca, cb, h⟩
    refine ⟨A.image Fin.val, ?_, B.image Fin.val, ?_, ?_, ?_, ?_⟩
    · intro i hi
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_range.mpr ((left _).mp (ha hx))
    · intro i hi
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_Ico.mpr ⟨(right _).mp (hb hy), y.isLt⟩
    · rwa [Finset.card_image_of_injective _ Fin.val_injective]
    · rwa [Finset.card_image_of_injective _ Fin.val_injective]
    · intro i hi j hj
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hj
      exact (cross x y ((left _).mp (ha hx)) ((right _).mp (hb hy))).mp (h x hx y hy)
  · rintro ⟨A, ha, B, hb, ca, cb, h⟩
    have ax (i) (hi : i ∈ A) := Finset.mem_range.mp (ha hi)
    have by' (j) (hj : j ∈ B) := Finset.mem_Ico.mp (hb hj)
    have a i hi := (ax i hi).trans_le hl
    have b j hj := (by' j hj).2
    refine ⟨A.attachFin a, ?_, B.attachFin b, ?_, by rwa [Finset.card_attachFin],
      by rwa [Finset.card_attachFin], ?_⟩
    · exact fun x hx => (left x).mpr (ax _ ((Finset.mem_attachFin a).mp hx))
    · exact fun y hy => (right y).mpr (by' _ ((Finset.mem_attachFin b).mp hy)).1
    · intro x hx y hy
      have hx' := (Finset.mem_attachFin a).mp hx
      have hy' := (Finset.mem_attachFin b).mp hy
      exact (cross x y (ax _ hx') (by' _ hy').1).mpr (h _ hx' _ hy')

/-! ### The square of the omitted vertices -/

private def pairIndex (d n : ℕ) (e : ℕ × ℕ) := d + n * e.1 + e.2

private theorem row_lt {d n : ℕ} {e : ℕ × ℕ} (h : e.2 < n) :
    pairIndex d n e < d + n * (e.1 + 1) := by
  rw [pairIndex, Nat.mul_succ, ← Nat.add_assoc]
  exact Nat.add_lt_add_left h _

private theorem index_inj {n d : ℕ} {e f : ℕ × ℕ} (he : e.2 < n) (hf : f.2 < n)
    (h : pairIndex d n e = pairIndex d n f) : e = f := by
  have mono {a b : ℕ × ℕ} (ha : a.2 < n) (hab : a.1 < b.1) :
      pairIndex d n a < pairIndex d n b :=
    (row_lt ha).trans_le ((Nat.add_le_add_left (Nat.mul_le_mul_left _ hab) d).trans
      (Nat.le_add_right _ _))
  have eq := le_antisymm (le_of_not_gt fun h' => h.symm.not_lt (mono hf h'))
    (le_of_not_gt fun h' => h.not_lt (mono he h'))
  exact Prod.ext eq (by simpa [pairIndex, eq] using h)

private def block (l p n : ℕ) (S : Finset ℕ) :=
  Finset.Ico l (l + p) ∪ (S ×ˢ S).image (pairIndex (l + p) n)

private theorem block_card (l p : ℕ) {n : ℕ} {S : Finset ℕ} (h : S ⊆ Finset.range n) :
    (block l p n S).card = p + S.card * S.card := by
  unfold block
  rw [Finset.card_union_of_disjoint, Nat.card_Ico, Nat.add_sub_cancel_left,
    Finset.card_image_of_injOn, Finset.card_product]
  · exact fun _ he _ hf => index_inj (Finset.mem_range.mp (h (Finset.mem_product.mp he).2))
      (Finset.mem_range.mp (h (Finset.mem_product.mp hf).2))
  · apply Finset.disjoint_left.mpr
    intro j hj hm
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hm
    have := (Finset.mem_Ico.mp hj).2
    unfold pairIndex at this
    omega

private def skip (d n : ℕ) (E : Relation) (x y : ℕ) : Bool :=
  decide (y < d) || (List.range n).any fun u => (List.range n).any fun v =>
    decide (y = pairIndex d n (u, v)) && !decide (x = u) && !decide (x = v) &&
      (!decide (u < v) || E u v)

private theorem skip_iff {d n x y : ℕ} {E : Relation} :
    skip d n E x y = true ↔ y < d ∨ ∃ u < n, ∃ v < n,
      y = pairIndex d n (u, v) ∧ x ≠ u ∧ x ≠ v ∧ (u < v → E u v = true) := by
  simp [skip, List.any_eq_true, and_assoc, or_iff_not_imp_left]

private theorem skip_pair {d n x u v : ℕ} {E : Relation} (hv : v < n)
    (h : skip d n E x (pairIndex d n (u, v)) = true) :
    x ≠ u ∧ x ≠ v ∧ (u < v → E u v = true) := by
  rcases skip_iff.mp h with h' | ⟨a, _, b, hb, eq, h'⟩
  · unfold pairIndex at h'
    omega
  · have e : (u, v) = (a, b) := index_inj hv hb eq
    cases Prod.mk.inj e with | intro e₁ e₂ => rwa [e₁, e₂]

private def gadget (k n : ℕ) (E : Relation) :=
  let p := n + 1
  let l := p + k * k + k
  instanceOf (l + p + n * n) l (k + p + n * n) (skip (l + p) n E)

private theorem gadget_iff (k n : ℕ) (E : Relation) :
    VertexRankingFeasible (gadget k n E) ↔ ∃ S ⊆ Finset.range n, S.card = k ∧
      ∀ u ∈ S, ∀ v ∈ S, u < v → E u v = true := by
  let p := n + 1
  let l := p + k * k + k
  have hnl : n ≤ l := by omega
  have sr : Finset.range n ⊆ Finset.range l := Finset.range_mono hnl
  rw [gadget, partition_iff (r := p + k * k) (by omega) (by omega)]
  constructor
  · rintro ⟨A, ha, B, hb, ca, cb, h⟩
    let S := Finset.range n \ A
    have hs : S ⊆ Finset.range n := Finset.sdiff_subset
    have small : S.card ≤ k := by
      have h' := Finset.card_le_card (Finset.sdiff_subset_sdiff sr (Finset.Subset.refl A))
      rw [Finset.card_sdiff_of_subset ha, Finset.card_range, ca] at h'
      unfold S
      omega
    obtain ⟨a, ha'⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
    have read (u v : ℕ) (hv : v < n) (hy : pairIndex (l + p) n (u, v) ∈ B) :=
      fun x hx => skip_pair hv (h x hx _ hy)
    -- Every right pair selected in B must avoid A, and thus belongs to the square of S.
    have sub : B ⊆ block l p n S := by
      intro y hy
      rcases skip_iff.mp (h a ha' y hy) with hpad | ⟨u, hu, v, hv, rfl, _⟩
      · exact Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp (hb hy)).1, hpad⟩)
      · refine Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mk_mem_product ?_ ?_))
        · exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hu,
            fun hu' => (read u v hv hy u hu').1 rfl⟩
        · exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hv,
            fun hv' => (read u v hv hy v hv').2.1 rfl⟩
    have large := Finset.card_le_card sub
    rw [cb, block_card _ _ hs] at large
    have size : S.card = k := by nlinarith
    have full := Finset.eq_of_subset_of_card_le sub (by rw [block_card _ _ hs, size, cb])
    refine ⟨S, hs, size, fun u hu v hv => ?_⟩
    exact (read u v (Finset.mem_range.mp (hs hv)) (by
      rw [full]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mk_mem_product hu hv)))
      a ha').2.2
  · rintro ⟨S, hs, size, he⟩
    refine ⟨Finset.range l \ S, Finset.sdiff_subset, block l p n S, ?_, ?_,
      by rw [block_card _ _ hs, size], ?_⟩
    · intro j hj
      rcases Finset.mem_union.mp hj with hpad | hpair
      · exact Finset.Ico_subset_Ico le_rfl (Nat.le_add_right _ _) hpad
      obtain ⟨e, hem, rfl⟩ := Finset.mem_image.mp hpair
      obtain ⟨hu, hv⟩ := Finset.mem_product.mp hem
      refine Finset.mem_Ico.mpr ⟨by unfold pairIndex; omega, ?_⟩
      exact (row_lt (Finset.mem_range.mp (hs hv))).trans_le
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Finset.mem_range.mp (hs hu))) _)
    · rw [Finset.card_sdiff_of_subset (hs.trans sr), Finset.card_range, size]
      omega
    · intro x hx j hj
      apply skip_iff.mpr
      rcases Finset.mem_union.mp hj with hpad | hpair
      · exact .inl (Finset.mem_Ico.mp hpad).2
      obtain ⟨⟨u, v⟩, hem, rfl⟩ := Finset.mem_image.mp hpair
      obtain ⟨hu, hv⟩ := Finset.mem_product.mp hem
      have out := (Finset.mem_sdiff.mp hx).2
      exact .inr ⟨u, Finset.mem_range.mp (hs hu), v, Finset.mem_range.mp (hs hv), rfl,
        fun e => out (e.symm ▸ hu), fun e => out (e.symm ▸ hv), he _ hu _ hv⟩

/-! ### Polynomial-time enumeration and bit-string input -/

-- Loop counters are represented by blocks of zero bits, including the empty block for zero.
private def Width (a : Word → ℕ) := IsPolyTime fun s => List.replicate (a s) false

private theorem Width.ofLength {f : Word → Word} (hf : IsPolyTime f) :
    Width fun s => (f s).length := by
  simpa only [Width, Function.comp_def, Polynomial.eval_X] using hf.comp (polySize Polynomial.X)

private theorem Width.under {a : Word → ℕ} (ha : Width a) : Width (a ∘ afterFrame) :=
  polyAfterFrame.comp ha

private theorem Width.plus {a b : Word → ℕ} (ha : Width a) (hb : Width b) :
    Width fun s => a s + b s := by
  simpa only [Width, List.replicate_add] using polyAppend ha hb

private theorem Width.times {a b : Word → ℕ} (ha : Width a) (hb : Width b) :
    Width fun s => a s * b s := by
  have rep (m : ℕ) (xs : List ℕ) : (xs.flatMap fun _ => List.replicate m false) =
      List.replicate (xs.length * m) false := by
    induction xs with
    | nil => simp
    | cons _ xs ih => simp [ih, Nat.succ_mul, Nat.add_comm _ m]
  simpa only [Width, rep, List.length_range] using
    polyFlatMapRange (f := fun s _ => List.replicate (b s) false) ha hb.under

private theorem Width.encode {a : Word → ℕ} (ha : Width a) :
    IsPolyTime fun s => bitEncode (a s) := by
  have h := (IsPolyTime.comp ha CardinalitySubsetSum.polyFramedLength).comp polyFirstFrame
  have strip (w : Word) : firstFrame (delimit w) = w := by
    simpa using firstFrame_delimit w []
  simpa only [Function.comp_def, List.length_replicate, strip, BinaryNatEncoding.bitEncode_nat]
    using h

private theorem Width.lt {a b : Word → ℕ} (ha : Width a) (hb : Width b) :
    IsPolyTime fun s => decide (a s < b s) := by
  simpa only [BinaryNatEncoding.bitEncode_nat, Computability.decode_encodeNat] using
    polyNatLt ha.encode hb.encode

private theorem Width.eq {a b : Word → ℕ} (ha : Width a) (hb : Width b) :
    IsPolyTime fun s => decide (a s = b s) := by
  simpa only [BinaryNatEncoding.bitEncode_nat, Computability.decode_encodeNat] using
    polyNatEq ha.encode hb.encode

-- A bounded search succeeds iff emitting a bit for each witness gives nonempty output.
private theorem anyIndex {n : Word → ℕ} {P : Word → ℕ → Bool} (hn : Width n)
    (hp : IsPolyTime fun s => P (afterFrame s) (firstFrame s).length) :
    IsPolyTime fun s => (List.range (n s)).any (P s) := by
  have search := polyFlatMapRange (f := fun s i => if P s i then [false] else []) hn
    (polyIte hp (polyConst [false]) (polyConst []))
  convert polyNotB (search.comp polyIsEmpty) using 2 with s
  simp only [Function.comp_apply]
  generalize List.range (n s) = l
  induction l with
  | nil => rfl
  | cons i l ih => cases h : P s i <;> simp [h, ih]

-- Count the ones before the first or second separator of the CLIQUE encoding.
private def tally (state : Fin 3) (b : Bool) : Fin 3 × Word :=
  if b then (state, if state = 1 then [false] else [])
  else (⟨state.val - 1, by omega⟩, [])

private def fieldSize (i : Fin 3) (s : Word) := (scan tally (fun _ => []) i s).length

private theorem width_field (i : Fin 3) : Width (fieldSize i) := Width.ofLength (polyScan _ _ _)

private theorem field_eq (k n : ℕ) (xs : Word) :
    fieldSize 1 (encodeKG k n xs) = k ∧ fieldSize 2 (encodeKG k n xs) = n := by
  have zero (ys : Word) : fieldSize 0 ys = 0 := by
    induction ys with
    | nil => rfl
    | cons b ys ih => cases b <;> exact ih
  have one (m : ℕ) (ys : Word) : fieldSize 1 (List.replicate m true ++ false :: ys) = m := by
    induction m with
    | zero => exact zero ys
    | succ m ih =>
      rw [List.replicate_succ]
      change fieldSize 1 (List.replicate m true ++ false :: ys) + 1 = _
      rw [ih]
  refine ⟨one k _, ?_⟩
  induction k with
  | zero => exact one n xs
  | succ k ih => rw [encodeKG, List.replicate_succ]; exact ih

-- The public CLIQUE-to-DENSEST map supplies the actual canonical edge-list field.
private def endpoints (s : Word) :=
  (Computability.decodeNat (firstFrame s), Computability.decodeNat (afterFrame s))

private def edgeAt (s : Word) (u v : ℕ) :=
  anyF (fun a b => decide (endpoints a = endpoints b)) (bitEncode (u, v))
    (firstFrame (afterFrame (CliqueCorrect.cliqueToDensest s)))

private theorem edgeAt_correct {k n u v : ℕ} {bits : Word} (hb : bits.length = (pairs n).length)
    (huv : u < v) (hv : v < n) : edgeAt (encodeKG k n bits) u v = true ↔
      adjBits n bits u v = true := by
  have ep (e : ℕ × ℕ) : endpoints (bitEncode e) = e := by
    change endpoints (delimit (bitEncode e.1) ++ bitEncode e.2) = e
    simp [endpoints, BinaryNatEncoding.bitEncode_nat, Computability.decode_encodeNat]
  let es := CliqueCorrect.edgesOfBits n bits
  have field : firstFrame (afterFrame (CliqueCorrect.cliqueToDensest (encodeKG k n bits))) =
      bitEncode es := by
    simp only [CliqueCorrect.cliqueToDensest, decodeKG_encodeKG, hb, ↓reduceIte]
    change firstFrame (afterFrame (delimit (bitEncode n) ++
      (delimit (bitEncode es) ++ bitEncode (k, k.choose 2)))) = _
    simp
  rw [edgeAt, field, anyF, ← CliqueCorrect.mem_edges hb huv hv]
  change (match undelimitBlocks ((es.map bitEncode).map delimit).flatten with
    | some bs => bs.any (fun b => decide (endpoints (bitEncode (u, v)) = endpoints b))
    | none => false) = true ↔ (u, v) ∈ es
  rw [undelimitBlocks_flatten_delimit]
  simp [List.any_eq_true, ep]

private theorem edgeAt_poly {f : Word → Word} {u v : Word → ℕ} (hf : IsPolyTime f) (hu : Width u)
    (hv : Width v) : IsPolyTime fun s => edgeAt (f s) (u s) (v s) := by
  apply polyAnyF _ (polyPack hu.encode hv.encode)
    (((hf.comp CliqueReduction.isPolyTime_cliqueToDensest).comp polyAfterFrame).comp polyFirstFrame)
  convert IsPolyTime.combine Bool.and
    (polyNatEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
    (polyNatEq (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame))
    using 2 with s
  apply Bool.eq_iff_iff.mpr
  simp [endpoints]

private theorem skip_poly {d n x y : Word → ℕ} {f : Word → Word}
    (hd : Width d) (hn : Width n) (hf : IsPolyTime f) (hx : Width x) (hy : Width y) :
    IsPolyTime fun s => skip (d s) (n s) (edgeAt (f s)) (x s) (y s) := by
  unfold skip
  refine IsPolyTime.combine Bool.or (hy.lt hd) ?_
  apply anyIndex hn
  apply anyIndex hn.under
  have hv := Width.ofLength polyFirstFrame
  have hu := hv.under
  have hpos := (hd.under.under.plus (hn.under.under.times hu)).plus hv
  have ha := hx.under.under
  have lookup := edgeAt_poly (polyAfterFrame.comp (polyAfterFrame.comp hf)) hu hv
  exact IsPolyTime.combine Bool.and
    (IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and (hy.under.under.eq hpos)
      (polyNotB (ha.eq hu))) (polyNotB (ha.eq hv)))
    (IsPolyTime.combine Bool.or (polyNotB (hu.lt hv)) lookup)

private def emit (l : ℕ) (gap : Relation) (x y : ℕ) :=
  if includePair l gap x y then delimit (bitEncode (x, y)) else []

private theorem encode_edges (N l K : ℕ) (gap : Relation) :
    bitEncode (instanceOf N l K gap).2.1 =
      (List.range N).flatMap fun i => (List.range N).flatMap (emit l gap i) := by
  have wire (xs : List (ℕ × ℕ)) :
      bitEncode (xs.filter fun e => includePair l gap e.1 e.2) =
        xs.flatMap (fun e => emit l gap e.1 e.2) := by
    induction xs with
    | nil => rfl
    | cons e xs ih =>
      rw [List.filter_cons, List.flatMap_cons, emit]
      split
      · exact congrArg (delimit (bitEncode e) ++ ·) ih
      · exact ih
  unfold instanceOf
  simp only [wire, SProd.sprod, List.product, List.flatMap_assoc, List.flatMap_map]

private theorem instance_poly {N l K d n : Word → ℕ} (hN : Width N) (hl : Width l)
    (hK : Width K) (hd : Width d) (hn : Width n) :
    IsPolyTime fun s => bitEncode (instanceOf (N s) (l s) (K s) (skip (d s) (n s) (edgeAt s))) := by
  have edges : IsPolyTime fun s => bitEncode
      (instanceOf (N s) (l s) (K s) (skip (d s) (n s) (edgeAt s))).2.1 := by
    simp_rw [encode_edges]
    apply polyFlatMapRange hN
    apply polyFlatMapRange hN.under
    have hj := Width.ofLength polyFirstFrame
    have hi := hj.under
    have bound := hl.under.under
    have test := skip_poly hd.under.under hn.under.under (polyAfterFrame.comp polyAfterFrame) hi hj
    have keep := IsPolyTime.combine Bool.and (hi.lt hj) (polyNotB (IsPolyTime.combine Bool.and
      (IsPolyTime.combine Bool.and (hi.lt bound) (polyNotB (hj.lt bound))) test))
    exact polyIte keep ((polyPack hi.encode hj.encode).comp polyDelimit) (polyConst [])
  exact polyPack hN.encode (polyPack edges hK.encode)

private def transform (s : Word) := bitEncode (gadget (fieldSize 1 s) (fieldSize 2 s) (edgeAt s))

private theorem transform_poly : IsPolyTime transform := by
  have hk := width_field 1
  have hn := width_field 2
  have hp := hn.plus (show Width (fun _ => 1) from polyConst _)
  have hl := (hp.plus (hk.times hk)).plus hk
  exact instance_poly ((hl.plus hp).plus (hn.times hn)) hl ((hk.plus hp).plus (hn.times hn))
    (hl.plus hp) hn

private theorem transform_correct (k n : ℕ) (bits : Word) (hb : bits.length = (pairs n).length) :
    cliqueDec (encodeKG k n bits) = vertexRankingDec (transform (encodeKG k n bits)) := by
  obtain ⟨hk, hn⟩ := field_eq k n bits
  have valid (E : Relation) : WellFormed (gadget k n E) := wf _ (by omega) (by omega)
  apply Bool.eq_iff_iff.mpr
  rw [cliqueDec, kgDec_encodeKG_eq_true, and_iff_right hb, CliqueCorrect.exists_natClique_iff]
  simp only [transform, hk, hn, vertexRankingDec, bitDecode_bitEncode, decide_eq_true_eq,
    valid, true_and, gadget_iff]
  apply exists_congr
  intro S
  have sub : (∀ v ∈ S, v < n) ↔ S ⊆ Finset.range n := by simp [Finset.subset_iff]
  rw [sub]
  refine and_congr_right fun hs => and_congr_right fun _ => ?_
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun hv => forall_congr' fun huv =>
      (edgeAt_correct hb huv (Finset.mem_range.mp (hs hv))).symm

/-- **SAT reduces to VERTEX RANKING (TREE-DEPTH).** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Bodlaender et al. (1998); Pothen (1988). -/
public theorem satDec_polyManyOneRed_vertexRanking :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec vertexRankingDec := by
  refine ⟨transform ∘ reduceClique, isPolyTime_reduceClique.comp transform_poly, fun s => ?_⟩
  rw [satDec_eq_cliqueDec_reduceClique, Function.comp_apply]
  unfold reduceClique
  cases Cslib.CookLevin.decodeCNF s with
  | none => exact transform_correct 1 0 [] rfl
  | some φ =>
    exact transform_correct φ.length (occs φ).length (cliqueBits φ) (by simp [cliqueBits])

end MetaMathlibExt.Complexity.NPComplete.VertexRanking
