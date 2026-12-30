/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.KemenyScoreFourVotersDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.KemenyScoreHardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PairEncodingConverter
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Ring

/-!
# SAT reduces to KEMENY SCORE with four voters

Source:
C. Dwork, R. Kumar, M. Naor and D. Sivakumar, "Rank aggregation methods for the Web",
Proceedings of the 10th International World Wide Web Conference (WWW 2001), 613-622,
doi:10.1145/371920.372165, Appendix B, Theorem 11;
P. Madarasi, "The complexity of Kemeny aggregation with three rankings", arXiv:2607.28588
(2026), Lemma 30.
-/

namespace MetaMathlibExt.Complexity.NPComplete.KemenyScoreFourVoters

open KemenyScore
open Cslib.Algorithms.Lean.Online.ListUpdate
open Cslib.Complexity.Karp
open BitstringEncoding

private abbrev Wire := Arc × ℕ

private def tag (m : ℕ) : List Arc → List Wire
  | [] => []
  | e :: es => (e, m + es.length) :: tag m es

private def endpoint (dst : Bool) (w : Wire) := if dst then w.1.2 else w.1.1

private def bucket (dst : Bool) (ws : List Wire) (x : ℕ) :=
  ws.filter fun w => endpoint dst w == x

private def groups (dst : Bool) (xs : List ℕ) (ws : List Wire) := xs.flatMap (bucket dst ws)

private def leaves (dst : Bool) (ws : List Wire) (x : ℕ) := (bucket dst ws x).map Prod.snd

private def block (last : Bool) (x : ℕ) (ys : List ℕ) :=
  if last then ys ++ [x] else x :: ys

private def ballot (dst last : Bool) (xs : List ℕ) (ws : List Wire) :=
  xs.flatMap fun x => block last x (leaves dst ws x)

private def penalty (π : List ℕ) (dst : Bool) (w : Wire) :=
  if dst then bad π (w.2, w.1.2) else bad π (w.1.1, w.2)

private def loss (π : List ℕ) (w : Wire) := penalty π false w + penalty π true w

private def centers (n a : ℕ) := size n + 5 * a

private def votes4 (xs : List ℕ) (ws : List Wire) :=
  [ballot false false xs ws, (ballot false true xs ws).reverse,
   ballot true true xs ws, (ballot true false xs ws).reverse]

private def budget (n a : ℕ) := 36 * (n + a) * (n + a) + 22 * n + 16 * a + 2

private def four (n : ℕ) (es : List Arc) : KemenyScoreInstance :=
  let m := centers n es.length
  (size (n + es.length), votes4 (List.range m) (tag m es), budget n es.length)

/-! ### Permutations and inversion counts -/

private theorem groups_perm (d : Bool) (xs : List ℕ) (ws : List Wire) (hn : xs.Nodup)
    (hm : ∀ w ∈ ws, endpoint d w ∈ xs) : (groups d xs ws).Perm ws := by
  induction xs generalizing ws with
  | nil =>
    cases ws with
    | nil => exact .nil
    | cons w ws => exact absurd (hm w List.mem_cons_self) List.not_mem_nil
  | cons x xs ih =>
    obtain ⟨hx, hn⟩ := List.nodup_cons.mp hn
    let p := fun w : Wire => endpoint d w == x
    let rest := ws.filter fun w => !p w
    have hr : ∀ w ∈ rest, endpoint d w ∈ xs := by
      intro w hw
      obtain ⟨hw, hne⟩ := List.mem_filter.mp hw
      exact (List.mem_cons.mp (hm w hw)).resolve_left (by simpa [p] using hne)
    have same : groups d xs ws = groups d xs rest := by
      apply List.flatMap_congr
      intro y hy
      have hxy : x ≠ y := by rintro rfl; contradiction
      simp only [bucket, rest, p, List.filter_filter]
      congr 1
      funext w
      rw [Bool.eq_iff_iff]
      simp
      grind
    change (bucket d ws x ++ groups d xs ws).Perm ws
    rw [same]
    exact ((ih rest hn hr).append_left _).trans (List.filter_append_perm p ws)

private theorem block_perm (last : Bool) (x : ℕ) (ys : List ℕ) :
    (block last x ys).Perm (x :: ys) := by
  cases last
  · exact .refl _
  · exact List.perm_append_comm (l₂ := [x])

private theorem ballot_perm (d last : Bool) (xs : List ℕ) (ws : List Wire) :
    (ballot d last xs ws).Perm (xs ++ (groups d xs ws).map Prod.snd) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    change (block last x (leaves d ws x) ++ ballot d last xs ws).Perm
      (x :: (xs ++ (bucket d ws x ++ groups d xs ws).map Prod.snd))
    rw [List.map_append]
    refine ((block_perm last x _).append ih).trans (.cons x ?_)
    change (leaves d ws x ++ (xs ++ _)).Perm _
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right _

private theorem inv_cons {x : ℕ} {xs π : List ℕ} (hn : (x :: xs).Nodup) (hx : x ∈ π) :
    inv (x :: xs) π = inv xs π + (xs.map fun y => bad π (x, y)).sum := by
  obtain ⟨hnot, hn⟩ := List.nodup_cons.mp hn
  let s := xs.toFinset.filter fun y => π.idxOf y < π.idxOf x
  have eq : invSet (x :: xs) π = invSet xs π ∪ s.image (Prod.mk x) := by
    ext ⟨a, b⟩
    simp only [invSet, s, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_product, List.mem_toFinset, List.mem_cons, Prod.mk.injEq, List.idxOf_cons,
      beq_iff_eq]
    grind
  have dj : Disjoint (invSet xs π) (s.image (Prod.mk x)) := by
    rw [Finset.disjoint_left]
    intro e he h
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp h
    exact hnot (mem_of_mem_invSet he).1
  unfold inv
  rw [eq, Finset.card_union_of_disjoint dj,
    Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
    ← List.sum_toFinset _ hn, Finset.card_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro y hy
  have hne : x ≠ y := fun e => hnot (e ▸ List.mem_toFinset.mp hy)
  have hidx := mt (List.idxOf_inj (y := y) hx).mp hne
  simp only [bad]
  split_ifs <;> omega

private def cross (π xs ys : List ℕ) :=
  (xs.map fun x => (ys.map fun y => bad π (x, y)).sum).sum

private theorem inv_append {xs ys π : List ℕ} (hn : (xs ++ ys).Nodup) (hm : xs ⊆ π) :
    inv (xs ++ ys) π = inv xs π + inv ys π + cross π xs ys := by
  induction xs with
  | nil => simp [inv, invSet, cross]
  | cons x xs ih =>
    have hx := hm List.mem_cons_self
    rw [List.cons_append] at hn ⊢
    rw [inv_cons hn hx, inv_cons (List.nodup_append.mp (by simpa using hn :
      (x :: xs ++ ys).Nodup)).1 hx,
      ih (List.nodup_cons.mp hn).2 (fun _ h => hm (List.mem_cons_of_mem x h))]
    simp only [cross, List.map_cons, List.map_append, List.sum_cons, List.sum_append]
    omega

private theorem cross_perm (π : List ℕ) {xs xs' ys ys' : List ℕ} (hl : xs.Perm xs')
    (hr : ys.Perm ys') : cross π xs ys = cross π xs' ys' := by
  unfold cross
  rw [(hl.map _).sum_eq]
  exact congrArg List.sum (List.map_congr_left fun x _ => (hr.map _).sum_eq)

private theorem block_delta (d : Bool) (ws : List Wire) (x : ℕ) (π : List ℕ)
    (hn : (x :: leaves d ws x).Nodup) (hm : x :: leaves d ws x ⊆ π) :
    inv (block d x (leaves d ws x)) π + (bucket d ws x).length =
      inv (block (!d) x (leaves d ws x)) π + 2 * ((bucket d ws x).map (penalty π d)).sum := by
  let ys := leaves d ws x
  have hx : x ∈ π := hm List.mem_cons_self
  have hy : ys ⊆ π := fun _ h => hm (List.mem_cons_of_mem x h)
  have front : inv (x :: ys) π = inv ys π + (ys.map fun y => bad π (x, y)).sum :=
    inv_cons hn hx
  have back : inv (ys ++ [x]) π = inv ys π + (ys.map fun y => bad π (y, x)).sum := by
    have nd : (ys ++ [x]).Nodup := (block_perm true x ys).nodup_iff.mpr hn
    rw [inv_append nd hy]
    simp [cross, show inv [x] π = 0 by simp [inv, invSet]]
  have total : (ys.map fun y => bad π (x, y)).sum + (ys.map fun y => bad π (y, x)).sum =
      (bucket d ws x).length := by
    rw [← List.sum_map_add]
    have h : (ys.map fun y => bad π (x, y) + bad π (y, x)) = ys.map fun _ => 1 := by
      apply List.map_congr_left
      intro y h
      have hne : x ≠ y := by rintro rfl; exact (List.nodup_cons.mp hn).1 h
      have hidx := mt (List.idxOf_inj (y := y) hx).mp hne
      simp only [bad]
      split_ifs <;> omega
    rw [h]
    simp [ys, leaves, Function.comp_def]
  have pen : (bucket d ws x).map (penalty π d) =
      ys.map fun y => if d then bad π (y, x) else bad π (x, y) := by
    unfold ys leaves
    rw [List.map_map]
    apply List.map_congr_left
    intro w hw
    have h := beq_iff_eq.mp (List.mem_filter.mp hw).2
    rw [← h]
    cases d <;> rfl
  rw [pen]
  change inv (block d x ys) π + _ = inv (block (!d) x ys) π + _
  cases d <;> simp only [block, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    front, back] <;> omega

private theorem ballot_delta (d : Bool) (xs : List ℕ) (ws : List Wire) (π : List ℕ)
    (hn : ∀ b, (ballot d b xs ws).Nodup) (hm : ∀ b, ballot d b xs ws ⊆ π) :
    inv (ballot d d xs ws) π + (groups d xs ws).length =
      inv (ballot d (!d) xs ws) π + 2 * ((groups d xs ws).map (penalty π d)).sum := by
  induction xs with
  | nil => simp [ballot, groups]
  | cons x xs ih =>
    let l := fun b => block b x (leaves d ws x)
    let r := fun b => ballot d b xs ws
    have nd (b : Bool) : (l b ++ r b).Nodup := hn b
    have sub (b : Bool) : l b ⊆ π := fun _ h => hm b (List.mem_append_left _ h)
    have tail := ih (fun b => (List.nodup_append.mp (nd b)).2.1)
      (fun b _ h => hm b (List.mem_append_right _ h))
    have head := block_delta d ws x π (List.nodup_append.mp (nd false)).1 (sub false)
    have hl : (l d).Perm (l (!d)) := (block_perm _ _ _).trans (block_perm _ _ _).symm
    have hr : (r d).Perm (r (!d)) := (ballot_perm ..).trans (ballot_perm ..).symm
    change inv (l d ++ r d) π + (bucket d ws x ++ groups d xs ws).length =
      inv (l (!d) ++ r (!d)) π + 2 * ((bucket d ws x ++ groups d xs ws).map _).sum
    rw [inv_append (nd d) (sub d), inv_append (nd (!d)) (sub (!d)), cross_perm π hl hr,
      List.length_append, List.map_append, List.sum_append]
    unfold l r
    omega

/-! ### Feasible rankings -/

private theorem tag_arcs (m : ℕ) (es : List Arc) : (tag m es).map Prod.fst = es := by
  induction es with
  | nil => rfl
  | cons _ _ ih => simp only [tag, List.map_cons, ih]

private theorem tag_names (m : ℕ) (es : List Arc) :
    (List.range m ++ (tag m es).map Prod.snd).Perm (List.range (m + es.length)) := by
  induction es with
  | nil => simp [tag]
  | cons e es ih =>
    rw [tag, List.map_cons, List.length_cons, ← Nat.add_assoc, List.range_succ]
    exact List.perm_middle.trans ((ih.cons _).trans (List.perm_append_comm (l₁ := [m + es.length])))

private theorem tag_lt {m : ℕ} {es : List Arc} {w : Wire} (hw : w ∈ tag m es) :
    w.2 < m + es.length :=
  List.mem_range.mp ((tag_names m es).mem_iff.mp
    (List.mem_append_right _ (List.mem_map.mpr ⟨w, hw, rfl⟩)))

private theorem order_keys (π : List ℕ) (m : ℕ) (es : List Arc) :
    ∃ k : ℕ → ℕ, (∀ x < m, k x = 2 * π.idxOf x) ∧
      ∀ w ∈ tag m es, k w.2 = 2 * π.idxOf w.1.1 + 1 := by
  induction es with
  | nil => exact ⟨fun x => 2 * π.idxOf x, fun _ _ => rfl, by simp [tag]⟩
  | cons e es ih =>
    obtain ⟨k, hk, ht⟩ := ih
    refine ⟨fun x => if x = m + es.length then 2 * π.idxOf e.1 + 1 else k x, ?_, ?_⟩
    · intro x hx
      simp only [show x ≠ m + es.length by omega, ↓reduceIte, hk x hx]
    · intro w hw
      rw [tag, List.mem_cons] at hw
      rcases hw with rfl | hw
      · simp
      · simp only [(tag_lt hw).ne, ↓reduceIte, ht w hw]

private theorem extend_rank {n : ℕ} {es : List Arc} (he : ∀ e ∈ es, valid n e) (π : List ℕ) :
    ∃ ρ : List ℕ, ρ.Perm (List.range (size (n + es.length))) ∧
      ((tag (centers n es.length) es).map (loss ρ)).sum ≤ cost π es := by
  let m := centers n es.length
  obtain ⟨k, hk, ht⟩ := order_keys π m es
  let le (x y : ℕ) := decide (k x ≤ k y)
  let ρ := (List.range (size (n + es.length))).mergeSort le
  have hr : ρ.Perm (List.range (size (n + es.length))) := List.mergeSort_perm _ _
  have hs : ρ.Pairwise (fun x y => le x y = true) := List.pairwise_mergeSort (le := le)
    (fun _ _ _ h₁ h₂ => decide_eq_true (le_trans (of_decide_eq_true h₁) (of_decide_eq_true h₂)))
    (by intro x y; simpa [le] using le_total (k x) (k y)) _
  have lt (x y : ℕ) (hx : x < m + es.length) (hy : y < m + es.length) (h : k x < k y) :
      ρ.idxOf x < ρ.idxOf y := by
    have hm : m + es.length = size (n + es.length) := by unfold m centers size; omega
    rw [hm] at hx hy
    have mx := hr.mem_iff.mpr (List.mem_range.mpr hx)
    have my := hr.mem_iff.mpr (List.mem_range.mpr hy)
    by_contra! hn
    have hne : ρ.idxOf x ≠ ρ.idxOf y := fun e => h.ne (congrArg k ((List.idxOf_inj mx).mp e))
    have hyx := List.pairwise_iff_getElem.mp hs _ _ (List.idxOf_lt_length_of_mem my)
      (List.idxOf_lt_length_of_mem mx) (by omega)
    rw [List.getElem_idxOf, List.getElem_idxOf] at hyx
    exact h.not_ge (of_decide_eq_true hyx)
  refine ⟨ρ, hr, ?_⟩
  unfold cost
  conv_rhs => rw [← tag_arcs m es, List.map_map]
  apply List.sum_le_sum
  intro w hw
  have hw' : w.1 ∈ es := by rw [← tag_arcs m es]; exact List.mem_map_of_mem hw
  obtain ⟨ha, hb, _⟩ := he w.1 hw'
  have ha' : w.1.1 < m := by unfold m centers; omega
  have hb' : w.1.2 < m := by unfold m centers; omega
  have first := lt w.1.1 w.2 (by omega) (tag_lt hw) (by rw [hk _ ha', ht w hw]; omega)
  have second (h : π.idxOf w.1.1 < π.idxOf w.1.2) :=
    lt w.2 w.1.2 (tag_lt hw) (by omega) (by rw [hk _ hb', ht w hw]; omega)
  simp only [loss, penalty, Bool.false_eq_true, ↓reduceIte, Function.comp_apply, bad, first]
  split_ifs <;> grind

private theorem cost_le_loss (π : List ℕ) (m : ℕ) (es : List Arc) :
    cost π es ≤ ((tag m es).map (loss π)).sum := by
  unfold cost
  conv_lhs => rw [← tag_arcs m es, List.map_map]
  apply List.sum_le_sum
  intro w _
  simp only [loss, penalty, Bool.false_eq_true, ↓reduceIte, Function.comp_apply, bad]
  split_ifs <;> omega

private theorem ballots_spec {n : ℕ} {es : List Arc} (he : ∀ e ∈ es, valid n e)
    {π : List ℕ} (hp : π.Perm (List.range (size (n + es.length)))) :
    WellFormed (four n es) ∧
      (((four n es).2.1.map fun v => inv v π).sum ≤ (four n es).2.2 ↔
        ((tag (centers n es.length) es).map (loss π)).sum ≤ 2 * n) := by
  let m := centers n es.length
  let xs := List.range m
  let ws := tag m es
  have hgroup (d : Bool) : (groups d xs ws).Perm ws := by
    apply groups_perm d xs ws List.nodup_range
    intro w hw
    have hw' : w.1 ∈ es := by rw [← tag_arcs m es]; exact List.mem_map_of_mem hw
    obtain ⟨hu, hv, _⟩ := he w.1 hw'
    apply List.mem_range.mpr
    unfold endpoint m centers
    split <;> omega
  have hperm (d b : Bool) : (ballot d b xs ws).Perm (List.range (size (n + es.length))) := by
    have hm : m + es.length = size (n + es.length) := by unfold m centers size; omega
    rw [← hm]
    exact (ballot_perm ..).trans ((((hgroup d).map Prod.snd).append_left xs).trans (tag_names m es))
  constructor
  · refine ⟨?_, rfl⟩
    change ∀ v ∈ votes4 xs ws, v.Perm (List.range (size (n + es.length)))
    simp only [votes4, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    exact ⟨hperm _ _, (List.reverse_perm _).trans (hperm _ _), hperm _ _,
      (List.reverse_perm _).trans (hperm _ _)⟩
  have score (d : Bool) : inv (ballot d d xs ws) π + inv (ballot d (!d) xs ws).reverse π +
      es.length = base (n + es.length) + 1 + 2 * (ws.map (penalty π d)).sum := by
    have h := ballot_delta d xs ws π (fun b => (hperm d b).nodup_iff.mpr List.nodup_range)
      (fun b => ((hperm d b).trans hp.symm).subset)
    have len : ws.length = es.length := by rw [← List.length_map (f := Prod.fst), tag_arcs]
    rw [(hgroup d).length_eq, len, ((hgroup d).map _).sum_eq] at h
    have := opposite hp (hperm d (!d))
    omega
  have hb : budget n es.length + 2 * es.length = 2 * (base (n + es.length) + 1) + 4 * n := by
    unfold budget base; ring
  change ((votes4 xs ws).map fun v => inv v π).sum ≤ budget n es.length ↔
    (ws.map (loss π)).sum ≤ 2 * n
  have hf := score false
  have ht := score true
  simp only [Bool.not_false, Bool.not_true] at hf ht
  unfold loss
  simp only [votes4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.sum_map_add]
  omega

private theorem correct {n : ℕ} {es : List Arc}
    (h : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = kemenyScoreFourVotersDec (bitEncode (four n (arcs n es))) := by
  have hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(h e he).1, (h e he).2.1⟩
  have ha := arcs_valid hb
  have hw := (ballots_spec ha (List.Perm.refl _)).1
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, and_iff_right hb, colorable_iff_exists_colProper h]
  simp only [kemenyScoreFourVotersDec, bitDecode_bitEncode, decide_eq_true_eq, hw, true_and]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨π, _, hle⟩ := rank_color hb hc
    obtain ⟨ρ, hr, hl⟩ := extend_rank ha π
    exact ⟨ρ, hr, (ballots_spec ha hr).2.mpr (hl.trans hle)⟩
  · rintro ⟨π, hp, hle⟩
    exact extract_color hb ((cost_le_loss π _ _).trans ((ballots_spec ha hp).2.mp hle))

/-! ### Polynomial-time encoding -/

open Cslib.Complexity Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst)
open DenseSAT.Converter (bitEncode_eq_flatMap bitEncode_cons)
open Polynomial (X C)

private def wireCode (w : Wire) := pack (arcCode w.1) (unary w.2)

section
variable {α : Type} {s : α → Bits} {m n : α → ℕ} {es : α → List Arc}

private theorem emitAdd (hm : Emits s fun x => unary (m x)) (hn : Emits s fun x => unary (n x)) :
    Emits s fun x => unary (m x + n x) := by
  have add (a b : ℕ) : unary a ++ unary b = unary (a + b) := (List.replicate_add ..).symm
  simpa only [add] using hm.append hn

private theorem emitLength (h : Emits s fun x => frames arcCode (es x)) :
    Emits s fun x => unary (es x).length := by
  have r := (Emits.const s []).each (out := fun _ _ => unary 1) h (Emits.const _ _) false
  have len (l : List Arc) : l.flatMap (fun _ => unary 1) = unary l.length := by
    change l.flatMap (fun _ => List.replicate 1 false) = List.replicate l.length false
    simp only [List.flatMap_def, List.map_const', List.flatten_replicate_replicate, mul_one]
  simpa only [Bool.false_eq_true, ↓reduceIte, len] using r

private theorem emitTag (hm : Emits s fun x => unary (m x))
    (h : Emits s fun x => frames arcCode (es x)) :
    Emits s fun x => frames wireCode (tag (m x) (es x)) := by
  have hi := Emits.self fun z : ℕ × Arc × List Arc =>
    pack (unary z.1) (pack (arcCode z.2.1) (frames arcCode z.2.2))
  obtain ⟨f, hf, he⟩ := (hi.snd.fst.pair (emitAdd hi.fst (emitLength hi.snd.snd))).frame
  obtain ⟨g, hg, heq⟩ := polyCollect hf false
  obtain ⟨_, hs, hs'⟩ := hm.pair h
  refine ⟨_, hs.comp hg, fun x => ?_⟩
  simp only [Function.comp_apply, hs', heq]
  generalize es x = ys
  induction ys with
  | nil => rfl
  | cons e ys ih =>
    have step : f (pack (unary (m x)) (pack (arcCode e) (frames arcCode ys))) =
        delimit (wireCode (e, m x + ys.length)) := he (m x, e, ys)
    rw [collect, ih, step, tag]
    rfl

end

private def pick (d : Bool) (x : ℕ) (w : Wire) :=
  if endpoint d w == x then delimit (bitEncode w.2) else []

private theorem emitPick {α : Type} (d : Bool) (x : α → ℕ) :
    Emits (fun z : α × Wire => pack (unary (x z.1)) (wireCode z.2))
      fun z => pick d (x z.1) z.2 := by
  have hi := Emits.self fun z : α × Wire =>
    pack (unary (x z.1)) (pack (pack (unary z.2.1.1) (unary z.2.1.2)) (unary z.2.2))
  have ep : Emits (fun z : α × Wire => pack (unary (x z.1)) (wireCode z.2))
      fun z => unary (endpoint d z.2) := by
    cases d
    · exact hi.snd.fst.fst
    · exact hi.snd.fst.snd
  obtain ⟨_, ha, ha'⟩ := ep.binary
  obtain ⟨_, hb, hb'⟩ := hi.fst.binary
  obtain ⟨_, hw, hw'⟩ := hi.snd.snd.binary.frame
  refine ⟨_, polyIte (polyNatEq ha hb) hw (polyConst []), fun z => ?_⟩
  have code : pack (pack (unary z.2.1.1) (unary z.2.1.2)) (unary z.2.2) = wireCode z.2 := rfl
  have b := hb' z
  have w := hw' z
  simp only [code] at b w
  rw [ha']
  simp only [b, w, pick, BinaryNatEncoding.bitEncode_nat, Computability.decode_encodeNat,
    decide_eq_true_eq, beq_iff_eq]

private def turn {β : Type} (rev : Bool) (ys : List β) := if rev then ys.reverse else ys

private theorem emitLeaves {α : Type} {s : α → Bits} {xs : α → List Wire} {i : α → ℕ}
    (d rev : Bool) (hi : Emits s fun z => unary (i z))
    (hw : Emits s fun z => frames wireCode (xs z)) :
    Emits s fun z => bitEncode (turn rev (leaves d (xs z) (i z))) := by
  have eq (x : ℕ) (ws : List Wire) : ws.flatMap (pick d x) = bitEncode (leaves d ws x) := by
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      rw [List.flatMap_cons, ih]
      unfold leaves bucket pick
      rw [List.filter_cons]
      split <;> simp [bitEncode_cons]
  have h := hi.each (out := fun z => pick d (i z)) hw (emitPick d i) rev
  cases rev <;> simpa only [eq, leaves, bucket, turn, Bool.false_eq_true, ↓reduceIte,
    List.filter_reverse, List.map_reverse] using h

private theorem emitBallot {α : Type} {s : α → Bits} {ws : α → List Wire} {m : α → ℕ}
    (d rev : Bool) (hm : Emits s fun z => unary (m z))
    (hw : Emits s fun z => frames wireCode (ws z)) :
    Emits s fun z => bitEncode (turn rev (ballot d (if rev then !d else d) (List.range (m z))
      (ws z))) := by
  let out := fun (z : α) (x : ℕ) =>
    bitEncode (turn rev (block (if rev then !d else d) x (leaves d (ws z) x)))
  have hi := Emits.self fun z : α × ℕ => pack (frames wireCode (ws z.1)) (unary z.2)
  have he : Emits (fun z : α × ℕ => pack (frames wireCode (ws z.1)) (unary z.2))
      fun z => out z.1 z.2 := by
    have l := emitLeaves d rev hi.snd hi.fst
    have v := hi.snd.binary.frame
    cases d
    · cases rev <;> simpa [out, turn, block, bitEncode_eq_flatMap] using v.append l
    · cases rev <;> simpa [out, turn, block, bitEncode_eq_flatMap] using l.append v
  have h := hw.each (out := out) hm.range he rev
  cases rev <;> simpa only [out, ballot, turn, Bool.false_eq_true, ↓reduceIte,
    List.reverse_flatMap, Function.comp_def, bitEncode_eq_flatMap, List.flatMap_assoc] using h

private theorem emitFour : Emits graphInput fun g => bitEncode (four g.1 (arcs g.1 g.2)) := by
  let a := fun g : ℕ × List Arc => (arcs g.1 g.2).length
  have hn := parseGraph.fst
  have ha : Emits graphInput fun g => unary (a g) := emitLength emitArcs
  have hm : Emits graphInput fun g => unary (centers g.1 (a g)) :=
    emitAdd (hn.calcSize (C 6 * X + C 2) (by simp [size])) (ha.calcSize (C 5 * X) (by simp))
  have hs : Emits graphInput fun g => unary (size (g.1 + a g)) :=
    (emitAdd hn ha).calcSize (C 6 * X + C 2) (by simp [size])
  have hb : Emits graphInput fun g => unary (budget g.1 (a g)) := by
    have sq : Emits graphInput fun g => unary (36 * (g.1 + a g) * (g.1 + a g)) :=
      (emitAdd hn ha).calcSize (C 36 * X * X) (by simp)
    have b : Emits graphInput fun g => unary (22 * g.1) := hn.calcSize (C 22 * X) (by simp)
    have c : Emits graphInput fun g => unary (16 * a g + 2) :=
      ha.calcSize (C 16 * X + C 2) (by simp)
    simpa only [budget, Nat.add_assoc] using emitAdd (emitAdd sq b) c
  have hw := emitTag hm emitArcs
  have pair (d : Bool) := (emitBallot d false hm hw).frame.append (emitBallot d true hm hw).frame
  have hv : Emits graphInput fun g => bitEncode (four g.1 (arcs g.1 g.2)).2.1 := by
    simpa [four, votes4, turn, a, bitEncode_eq_flatMap, List.append_assoc] using
      (pair false).append (pair true)
  exact hs.binary.pair (hv.pair hb.binary)

/-- **SAT reduces to KEMENY SCORE with four voters.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Dwork, Kumar, Naor and Sivakumar (2001), Theorem 11;
Madarasi (2026), Lemma 30. -/
public theorem satDec_polyManyOneRed_kemenyScoreFourVoters :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec kemenyScoreFourVotersDec := by
  obtain ⟨f, hf, he⟩ := emitFour
  refine ⟨f ∘ reduceCol, isPolyTime_reduceCol.comp hf, fun x => ?_⟩
  obtain ⟨n, es, hx, h⟩ := GraphColoring.Hardness.reduceCol_range x
  have hout : f (encodeE n es) = bitEncode (four n (arcs n es)) := he (n, es)
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, hx, hout]
  exact correct h

end MetaMathlibExt.Complexity.NPComplete.KemenyScoreFourVoters
