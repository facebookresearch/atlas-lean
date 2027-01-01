/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.GameTheory.SymmetricNetworkCongestion.Internal.FlowAlgorithm
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolyTime.Fold
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# The minimum-cost flow algorithm runs in polynomial time

Every step of the algorithm in
`CSLibExt.GameTheory.SymmetricNetworkCongestion.Internal.FlowAlgorithm` is assembled from the
closure properties of `Cslib.Complexity.PolynomialEncoding.PolyRaw`. Size bounds are needed only
for its folds:

* the fold that picks a cheapest entry returns one of the entries;
* relaxing an arc adds at most one entry to the log, and that entry exceeds a logged one by at most
  a fixed multiple of the size of the arc, up to a constant;
* a round of augmenting or peeling raises each load by at most one, and a round of peeling writes
  down one more path, of size polynomial in the size of the states;
* the common denominator has at most one bit more than all denominators together.

This module is internal to `CSLibExt.GameTheory.SymmetricNetworkCongestion`. Its declarations are
public only because modules cannot share private ones.
-/

public section

namespace MathlibExt.GameTheory.SymmetricNetworkCongestion.Internal

open Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.BinaryNatEncoding
open MetaMathlibExt.ComplexityTheory.PolyTime (len_pair len_cons len_nil len_append)
open MetaMathlibExt.TM2Composition (eval_mono)

variable {α β γ δ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
  [BitstringEncoding δ]

/-! ### Closure properties applied to components of a larger map -/

theorem polyRaw_fst {f : α → β × γ} (hf : PolyRaw f) : PolyRaw (fun a => (f a).1) := hf.comp .fst

theorem polyRaw_snd {f : α → β × γ} (hf : PolyRaw f) : PolyRaw (fun a => (f a).2) := hf.comp .snd

theorem polyRaw_lt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => decide (f a < g a)) := (hf.pair hg).comp .natLt

theorem polyRaw_eq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => decide (f a = g a)) := (hf.pair hg).comp .natEq

theorem polyRaw_if_pos {f : α → ℕ} {g h : α → β} (hf : PolyRaw f) (hg : PolyRaw g)
    (hh : PolyRaw h) : PolyRaw (fun a => if 0 < f a then g a else h a) :=
  ((polyRaw_lt (.const 0) hf).ite hg hh).congr fun a => by simp

theorem polyRaw_filter {h : α → List δ} {p : α → δ → Bool} (hh : PolyRaw h)
    (hp : PolyRaw (fun q : α × δ => p q.1 q.2)) : PolyRaw (fun a => (h a).filter (p a)) := by
  have hg : PolyRaw (fun q : α × δ => (Option.guard (p q.1) q.2).toList) :=
    (hp.ite PolyRaw.snd.singleton .nil).congr fun q => by rw [Option.guard]; split_ifs <;> rfl
  exact (PolyRaw.listFlatMap (f := fun a d => (Option.guard (p a) d).toList) hh hg).congr
    fun a => by rw [← List.filterMap_eq_flatMap_toList, List.filterMap_eq_filter]

theorem polyRaw_take_one {h : α → List δ} (hh : PolyRaw h) : PolyRaw (fun a => (h a).take 1) :=
  ((hh.pair (.const 0)).comp .dropTakeOne).congr fun a => by simp

theorem polyRaw_mem {e : α → ℕ} {P : α → List ℕ} (he : PolyRaw e) (hP : PolyRaw P) :
    PolyRaw (fun a => decide (e a ∈ P a)) := by
  have h : PolyRaw (fun q : α × ℕ => decide (q.2 = e q.1)) := polyRaw_eq .snd (PolyRaw.fst.comp he)
  refine (polyRaw_lt (.const 0) ((polyRaw_filter (p := fun a (n : ℕ) => decide (n = e a))
    hP h).comp .length)).congr fun a => ?_
  rw [decide_eq_decide, List.length_pos_iff_exists_mem]
  simp only [List.mem_filter, decide_eq_true_eq, exists_eq_right]

theorem exists_length_bound {g : α → β} (hg : PolyRaw g) :
    ∃ q : Polynomial ℕ, ∀ a, (bitEncode (g a)).length ≤ q.eval (bitEncode a).length := by
  obtain ⟨F, hF, he⟩ := hg
  obtain ⟨q, hq⟩ := hF.length_bound
  exact ⟨q, fun a => by rw [← he]; exact hq _⟩

/-! ### Sizes -/

theorem two_mul_length_lt_of_mem {a : α} {l : List α} (h : a ∈ l) :
    2 * (bitEncode a).length < (bitEncode l).length := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem h
  rw [len_append, len_cons]; omega

theorem length_bitEncode_le_mul (l : List α) {n : ℕ} (h : ∀ a ∈ l, (bitEncode a).length ≤ n) :
    (bitEncode l).length ≤ l.length * (2 * n + 1) := by
  rw [PolyRaw.encode_list, List.length_flatten, List.map_map, List.map_map]
  refine (List.sum_le_length_nsmul _ (2 * n + 1) fun x hx => ?_).trans_eq (by simp)
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  simpa [length_delimit] using h a ha

theorem size_add_le (a b : ℕ) : (a + b).size ≤ a.size + b.size := by
  have h : (a + 1) * (b + 1) ≤ 2 ^ a.size * 2 ^ b.size :=
    Nat.mul_le_mul (Nat.lt_size_self a) (Nat.lt_size_self b)
  rw [Nat.size_le, pow_add]
  exact lt_of_lt_of_le (by rw [Nat.add_mul, Nat.mul_add]; omega) h

/-! ### Cheapest walks -/

theorem polyRaw_cheapest : PolyRaw (fun p : Entry × List Entry => cheapest p.1 p.2) := by
  have hc : PolyRaw (fun p : Entry × Entry => p.2.2.1) := polyRaw_fst (polyRaw_snd .snd)
  have hd : PolyRaw (fun p : Entry × Entry => p.1.2.1) := polyRaw_fst (polyRaw_snd .fst)
  have hlt : PolyRaw (fun p : Entry × Entry => costLt p.2.2.1 p.1.2.1) :=
    polyRaw_lt (PolyRaw.natAdd (polyRaw_fst hc) (polyRaw_snd hd))
      (PolyRaw.natAdd (polyRaw_fst hd) (polyRaw_snd hc))
  refine PolyRaw.foldl (f := fun p : Entry × Entry => if costLt p.2.2.1 p.1.2.1 then p.2 else p.1)
    (hlt.ite .snd .fst) Polynomial.X fun e l => ?_
  have h := len_pair e l
  change (bitEncode (cheapest e l)).length ≤ _
  rw [Polynomial.eval_X, h]
  rcases List.mem_cons.1 (cheapest_spec l e).1 with h' | h'
  · rw [h']; omega
  · have := two_mul_length_lt_of_mem h'; omega

theorem polyRaw_bestAt {T : α → List Entry} {v : α → ℕ} (hT : PolyRaw T) (hv : PolyRaw v) :
    PolyRaw (fun a => bestAt (T a) (v a)) := by
  have h₁ : PolyRaw (fun q : α × Entry => decide (q.2.1 = v q.1)) :=
    polyRaw_eq (polyRaw_fst .snd) (PolyRaw.fst.comp hv)
  have h₂ : PolyRaw (fun a => entriesAt (T a) (v a)) :=
    polyRaw_filter (p := fun a (e : Entry) => decide (e.1 = v a)) hT h₁
  exact PolyRaw.listMap (f := fun a e => cheapest e (entriesAt (T a) (v a)))
    (polyRaw_take_one h₂) ((PolyRaw.snd.pair (PolyRaw.fst.comp h₂)).comp polyRaw_cheapest)

theorem polyRaw_relax : PolyRaw (fun p : List Entry × Arc => relax p.1 p.2) := by
  have ha : PolyRaw (fun q : (List Entry × Arc) × Entry => q.1.2) := polyRaw_snd .fst
  have hc := polyRaw_fst (polyRaw_snd (polyRaw_snd ha))
  have hd : PolyRaw (fun q : (List Entry × Arc) × Entry => q.2.2.1) :=
    polyRaw_fst (polyRaw_snd .snd)
  exact (PolyRaw.listMap (h := fun p : List Entry × Arc => bestAt p.1 p.2.2.1) (f := fun p e =>
      ((p.2.1, (p.2.2.2.1.1 + e.2.1.1, p.2.2.2.1.2 + e.2.1.2), p.2 :: e.2.2) : Entry))
    (polyRaw_bestAt .fst (polyRaw_fst (polyRaw_snd .snd)))
    ((polyRaw_fst ha).pair (((PolyRaw.natAdd (polyRaw_fst hc) (polyRaw_fst hd)).pair
      (PolyRaw.natAdd (polyRaw_snd hc) (polyRaw_snd hd))).pair
        (ha.cons (polyRaw_snd (polyRaw_snd .snd)))))).append .fst

theorem length_relax_le {T : List Entry} {a : Arc} {n : ℕ}
    (h : ∀ e ∈ T, (bitEncode e).length ≤ n) : (relax T a).length ≤ T.length + 1 ∧
      ∀ e ∈ relax T a, (bitEncode e).length ≤ n + (10 * (bitEncode a).length + 10) := by
  rcases bestAt_spec T a.2.1 with ⟨hb, -⟩ | ⟨e₀, he₀, hb, -, -⟩
  · simp only [relax, hb, List.map_nil, List.nil_append]
    exact ⟨Nat.le_succ _, fun e he => (h e he).trans (Nat.le_add_right _ _)⟩
  · simp only [relax, hb, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.length_cons, List.forall_mem_cons]
    refine ⟨le_rfl, ?_, fun e he => (h e he).trans (Nat.le_add_right _ _)⟩
    have h₁ := h _ he₀
    obtain ⟨u, v, ⟨p, q⟩, i⟩ := a
    obtain ⟨w, ⟨p', q'⟩, l⟩ := e₀
    have h₂ := size_add_le p p'
    have h₃ := size_add_le q q'
    simp only [len_pair, len_cons, length_bitEncode] at h₁ ⊢
    omega

theorem length_foldl_relax_le (m : ℕ) : ∀ (L : List Arc) (T : List Entry) (n : ℕ),
    (∀ e ∈ T, (bitEncode e).length ≤ n) → (∀ a ∈ L, (bitEncode a).length ≤ m) →
    (L.foldl relax T).length ≤ T.length + L.length ∧
      ∀ e ∈ L.foldl relax T, (bitEncode e).length ≤ n + L.length * (10 * m + 10)
  | [], T, n, hT, _ => by simpa using hT
  | a :: L, T, n, hT, hL => by
    obtain ⟨h₁, h₂⟩ := length_relax_le (a := a) hT
    have h₃ := hL a List.mem_cons_self
    obtain ⟨h₄, h₅⟩ := length_foldl_relax_le m L (relax T a) (n + (10 * m + 10))
      (fun e he => (h₂ e he).trans (by omega)) fun b hb => hL b (List.mem_cons_of_mem _ hb)
    rw [List.foldl_cons, List.length_cons]
    refine ⟨by omega, fun e he => (h₅ e he).trans ?_⟩
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem polyRaw_foldl_relax : PolyRaw (fun p : List Entry × List Arc => p.2.foldl relax p.1) := by
  refine PolyRaw.foldl polyRaw_relax ((2 * Polynomial.X) *
    (2 * (Polynomial.X + Polynomial.X * (10 * Polynomial.X + 10)) + 1)) fun T L => ?_
  have h := len_pair T L
  generalize (bitEncode (T, L)).length = n at h ⊢
  obtain ⟨h₁, h₂⟩ := length_foldl_relax_le n L T n
    (fun e he => by have := two_mul_length_lt_of_mem he; omega)
    (fun a ha => by have := two_mul_length_lt_of_mem ha; omega)
  have h₃ := PolyRaw.length_le_encode_list T
  have h₄ := PolyRaw.length_le_encode_list L
  have h₅ : L.length * (10 * n + 10) ≤ n * (10 * n + 10) := Nat.mul_le_mul_right _ (by omega)
  refine (length_bitEncode_le_mul _ h₂).trans ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat,
    Polynomial.eval_one]
  exact Nat.mul_le_mul (by omega) (by omega)

theorem polyRaw_cheapestWalk {A : α → List Arc} {s t : α → ℕ} (hA : PolyRaw A) (hs : PolyRaw s)
    (ht : PolyRaw t) : PolyRaw (fun a => cheapestWalk (A a) (s a) (t a)) := by
  have h : PolyRaw (fun a => walkLog (A a) (t a)) :=
    ((ht.pair ((PolyRaw.const (0, 0)).pair .nil)).singleton.pair
      (PolyRaw.listFlatMap (f := fun a _ => A a) hA (PolyRaw.fst.comp hA))).comp
        polyRaw_foldl_relax
  exact PolyRaw.listFlatMap (f := fun _ e => e.2.2) (polyRaw_bestAt h hs)
    (polyRaw_snd (polyRaw_snd .snd))

/-! ### Augmenting and peeling -/

theorem polyRaw_residualArcs {S : α → List ArcState} (hS : PolyRaw S) :
    PolyRaw (fun a => residualArcs (S a)) := by
  have hcosts : PolyRaw (fun r : ArcState => r.2.2.2.1) :=
    polyRaw_fst (polyRaw_snd (polyRaw_snd (polyRaw_snd .id)))
  have hload : PolyRaw (fun r : ArcState => r.2.2.2.2) :=
    polyRaw_snd (polyRaw_snd (polyRaw_snd (polyRaw_snd .id)))
  have hr : PolyRaw (fun q : ArcState × ℕ => q.1) := .fst
  have hc : PolyRaw (fun q : ArcState × ℕ => q.2) := .snd
  have htail := polyRaw_fst (polyRaw_snd hr)
  have hhead := polyRaw_fst (polyRaw_snd (polyRaw_snd hr))
  have h₁ : PolyRaw (fun r : ArcState => ((r.2.2.2.1.drop r.2.2.2.2).take 1).map fun c =>
      ((r.2.1, r.2.2.1, (c + 1, 0), (r.1, true)) : Arc)) :=
    PolyRaw.listMap (h := fun r : ArcState => (r.2.2.2.1.drop r.2.2.2.2).take 1)
      (f := fun r c => ((r.2.1, r.2.2.1, (c + 1, 0), (r.1, true)) : Arc))
      ((hcosts.pair hload).comp .dropTakeOne)
      (htail.pair (hhead.pair (((hc.comp .succ).pair (.const 0)).pair
        ((polyRaw_fst hr).pair (.const true)))))
  have h₂ : PolyRaw (fun r : ArcState => ((r.2.2.2.1.drop (r.2.2.2.2 - 1)).take 1).map fun c =>
      ((r.2.2.1, r.2.1, (1, c), (r.1, false)) : Arc)) :=
    PolyRaw.listMap (h := fun r : ArcState => (r.2.2.2.1.drop (r.2.2.2.2 - 1)).take 1)
      (f := fun r c => ((r.2.2.1, r.2.1, (1, c), (r.1, false)) : Arc))
      ((hcosts.pair (PolyRaw.natSub hload (.const 1))).comp .dropTakeOne)
      (hhead.pair (htail.pair (((PolyRaw.const 1).pair hc).pair
        ((polyRaw_fst hr).pair (.const false)))))
  exact hS.comp (PolyRaw.listFlatMap (h := fun S : List ArcState => S) (f := fun _ r => _) .id
    (PolyRaw.snd.comp (h₁.append (polyRaw_if_pos hload h₂ .nil))))

theorem polyRaw_loadedArcs {S : α → List ArcState} (hS : PolyRaw S) :
    PolyRaw (fun a => loadedArcs (S a)) := by
  have hr : PolyRaw (fun r : ArcState => r) := .id
  have h : PolyRaw (fun r : ArcState => if 0 < r.2.2.2.2 then
      [((r.2.1, r.2.2.1, (1, 0), (r.1, false)) : Arc)] else []) :=
    polyRaw_if_pos (polyRaw_snd (polyRaw_snd (polyRaw_snd (polyRaw_snd hr))))
      (((polyRaw_fst (polyRaw_snd hr)).pair ((polyRaw_fst (polyRaw_snd (polyRaw_snd hr))).pair
        ((PolyRaw.const (1, 0)).pair ((polyRaw_fst hr).pair (.const false))))).singleton) .nil
  exact hS.comp (PolyRaw.listFlatMap (h := fun S : List ArcState => S) (f := fun _ r => _) .id
    (PolyRaw.snd.comp h))

theorem polyRaw_uses {W : α → List Arc} {e : α → ℕ} (hW : PolyRaw W) (he : PolyRaw e)
    (b : Bool) : PolyRaw (fun a => uses (W a) (e a) b) := by
  have htag : PolyRaw (fun q : α × Arc => q.2.2.2.2) := polyRaw_snd (polyRaw_snd (polyRaw_snd .snd))
  have h : PolyRaw (fun q : α × Arc => decide (q.2.2.2.2.1 = e q.1) && q.2.2.2.2.2 == b) :=
    (polyRaw_eq (polyRaw_fst htag) (PolyRaw.fst.comp he)).boolOp (fun u v => u && v == b)
      (polyRaw_snd htag)
  refine (polyRaw_lt (.const 0) ((polyRaw_filter (p := fun a (c : Arc) =>
    decide (c.2.2.2.1 = e a) && c.2.2.2.2 == b) hW h).comp .length)).congr fun a => ?_
  rw [uses, decide_eq_decide, List.length_pos_iff_exists_mem]
  simp only [List.mem_filter, List.mem_map, arcTag, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    Prod.ext_iff]

theorem polyRaw_reroute {W : α → List Arc} {S : α → List ArcState} (hW : PolyRaw W)
    (hS : PolyRaw S) : PolyRaw (fun a => reroute (W a) (S a)) := by
  have hr : PolyRaw (fun q : α × ArcState => q.2) := .snd
  have h₂ := polyRaw_snd hr
  have h₃ := polyRaw_snd h₂
  have h₄ := polyRaw_snd h₃
  have huses (b : Bool) : PolyRaw (fun q : α × ArcState => if uses (W q.1) q.2.1 b then 1 else 0) :=
    (polyRaw_uses (PolyRaw.fst.comp hW) (polyRaw_fst hr) b).ite (.const 1) (.const 0)
  exact PolyRaw.listMap (f := fun a (r : ArcState) =>
    (r.1, r.2.1, r.2.2.1, r.2.2.2.1, newLoad (W a) r.1 r.2.2.2.2)) hS
    ((polyRaw_fst hr).pair ((polyRaw_fst h₂).pair ((polyRaw_fst h₃).pair ((polyRaw_fst h₄).pair
      (PolyRaw.natSub (PolyRaw.natAdd (polyRaw_snd h₄) (huses true)) (huses false))))))

theorem length_reroute (W : List Arc) (S : List ArcState) : (reroute W S).length = S.length := by
  simp [reroute]

theorem length_bitEncode_reroute_le (W : List Arc) (S : List ArcState) :
    (bitEncode (reroute W S)).length ≤ (bitEncode S).length + 2 * S.length := by
  induction S with
  | nil => simp [reroute]
  | cons r S ih =>
    obtain ⟨e, u, v, c, n⟩ := r
    have h : (newLoad W e n).size ≤ n.size + 1 := by
      have := Nat.lt_size_self n
      rw [Nat.size_le, pow_succ]
      simp only [newLoad]
      split_ifs <;> omega
    change (bitEncode ((e, u, v, c, newLoad W e n) :: reroute W S)).length ≤ _
    simp only [len_cons, len_pair, length_bitEncode, List.length_cons]
    omega

-- The two terminals.
abbrev Terminals := ℕ × ℕ

theorem polyRaw_augment {c : α → Terminals} {S : α → List ArcState} (hc : PolyRaw c)
    (hS : PolyRaw S) : PolyRaw (fun a => augment (c a).1 (c a).2 (S a)) :=
  polyRaw_reroute (polyRaw_cheapestWalk (polyRaw_residualArcs hS) (polyRaw_fst hc) (polyRaw_snd hc))
    hS

theorem polyRaw_peeledPath {c : α → Terminals} {S : α → List ArcState} (hc : PolyRaw c)
    (hS : PolyRaw S) : PolyRaw (fun a =>
      (cheapestWalk (loadedArcs (S a)) (c a).1 (c a).2).map fun a => (arcTag a).1) :=
  PolyRaw.listMap (f := fun _ (a : Arc) => (arcTag a).1)
    (polyRaw_cheapestWalk (polyRaw_loadedArcs hS) (polyRaw_fst hc) (polyRaw_snd hc))
    (polyRaw_fst (polyRaw_snd (polyRaw_snd (polyRaw_snd .snd))))

theorem polyRaw_peel {c : α → Terminals} {q : α → List ArcState × List (List ℕ)}
    (hc : PolyRaw c) (hq : PolyRaw q) : PolyRaw (fun a => peel (c a).1 (c a).2 (q a)) :=
  (polyRaw_reroute (polyRaw_cheapestWalk (polyRaw_loadedArcs (polyRaw_fst hq)) (polyRaw_fst hc)
    (polyRaw_snd hc)) (polyRaw_fst hq)).pair
      ((polyRaw_snd hq).append (polyRaw_peeledPath hc (polyRaw_fst hq)).singleton)

/-! ### The loops over the players -/

-- A fold that carries a constant context.
theorem foldl_context {γ σ : Type} (f : γ → σ → σ) (c : γ) : ∀ (K : List Bool) (s : σ),
    K.foldl (fun p _ => (p.1, f p.1 p.2)) (c, s) = (c, K.foldl (fun s _ => f c s) s)
  | [], _ => rfl
  | _ :: K, s => foldl_context f c K (f c s)

theorem length_foldl_augment_le (s t n : ℕ) : ∀ (K : List Bool) (S : List ArcState),
    (bitEncode S).length + 2 * K.length * S.length ≤ n →
      (bitEncode (K.foldl (fun S _ => augment s t S) S)).length ≤ n
  | [], S, h => by simpa using h
  | _ :: K, S, h => by
    refine length_foldl_augment_le s t n K _ (le_trans ?_ h)
    have := length_bitEncode_reroute_le (cheapestWalk (residualArcs S) s t) S
    change (bitEncode (reroute (cheapestWalk (residualArcs S) s t) S)).length +
      2 * K.length * (reroute (cheapestWalk (residualArcs S) s t) S).length ≤ _
    rw [length_reroute, List.length_cons, Nat.mul_add, Nat.add_mul]
    omega

theorem polyRaw_foldl_augment {c : α → Terminals} {S : α → List ArcState} {K : α → List Bool}
    (hc : PolyRaw c) (hS : PolyRaw S) (hK : PolyRaw K) :
    PolyRaw (fun a => (K a).foldl (fun S _ => augment (c a).1 (c a).2 S) (S a)) := by
  have hstep : PolyRaw (fun q : (Terminals × List ArcState) × Bool =>
      (q.1.1, augment q.1.1.1 q.1.1.2 q.1.2)) :=
    (polyRaw_fst .fst).pair (polyRaw_augment (polyRaw_fst .fst) (polyRaw_snd .fst))
  have h := PolyRaw.foldl hstep (Polynomial.X + 2 * Polynomial.X * Polynomial.X) fun p K => by
    obtain ⟨c, S⟩ := p
    have h₀ := foldl_context (fun (c : Terminals) S => augment c.1 c.2 S) c K S
    beta_reduce at h₀ ⊢
    rw [h₀, len_pair]
    have h₁ := length_foldl_augment_le c.1 c.2 _ K S le_rfl
    have h₂ := PolyRaw.length_le_encode_list K
    have h₃ := PolyRaw.length_le_encode_list S
    have h₄ := len_pair (c, S) K
    rw [len_pair c S] at h₄
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
    have h₅ : 2 * K.length * S.length ≤
        2 * (bitEncode ((c, S), K)).length * (bitEncode ((c, S), K)).length :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  exact (polyRaw_snd (((hc.pair hS).pair hK).comp h)).congr fun a =>
    congrArg Prod.snd (foldl_context (fun (c : Terminals) S => augment c.1 c.2 S) (c a) (K a) (S a))

theorem length_foldl_peel_le (c : Terminals) {q : Polynomial ℕ}
    (hq : ∀ p : Terminals × List ArcState, (bitEncode ((cheapestWalk (loadedArcs p.2) p.1.1
      p.1.2).map fun a => (arcTag a).1)).length ≤ q.eval (bitEncode p).length) (n : ℕ) :
    ∀ (K : List Bool) (S : List ArcState) (Ps : List (List ℕ)),
      (bitEncode S).length + 2 * K.length * S.length ≤ n →
        (bitEncode (K.foldl (fun q _ => peel c.1 c.2 q) (S, Ps)).1).length ≤ n ∧
        (bitEncode (K.foldl (fun q _ => peel c.1 c.2 q) (S, Ps)).2).length ≤
          (bitEncode Ps).length + K.length * (2 * q.eval (2 * (bitEncode c).length + 1 + n) + 1)
  | [], S, Ps, h => by simpa using h
  | _ :: K, S, Ps, h => by
    have h₁ := length_bitEncode_reroute_le (cheapestWalk (loadedArcs S) c.1 c.2) S
    have h₂ := (hq (c, S)).trans (eval_mono q
      (show (bitEncode (c, S)).length ≤ 2 * (bitEncode c).length + 1 + n by rw [len_pair]; omega))
    obtain ⟨h₃, h₄⟩ := length_foldl_peel_le c hq n K
      (reroute (cheapestWalk (loadedArcs S) c.1 c.2) S)
      (Ps ++ [(cheapestWalk (loadedArcs S) c.1 c.2).map fun a => (arcTag a).1]) (by
        rw [List.length_cons, Nat.mul_add, Nat.add_mul] at h
        rw [length_reroute]
        omega)
    refine ⟨h₃, h₄.trans ?_⟩
    rw [len_append, len_cons, len_nil, List.length_cons, Nat.add_mul, Nat.one_mul]
    dsimp only at h₂
    omega

theorem polyRaw_foldl_peel {c : α → Terminals} {S : α → List ArcState} {K : α → List Bool}
    (hc : PolyRaw c) (hS : PolyRaw S) (hK : PolyRaw K) :
    PolyRaw (fun a => ((K a).foldl (fun q _ => peel (c a).1 (c a).2 q) (S a, [])).2) := by
  have hstep : PolyRaw (fun q : (Terminals × List ArcState × List (List ℕ)) × Bool =>
      (q.1.1, peel q.1.1.1 q.1.1.2 q.1.2)) :=
    (polyRaw_fst .fst).pair (polyRaw_peel (polyRaw_fst .fst) (polyRaw_snd .fst))
  obtain ⟨q, hq⟩ := exists_length_bound
    (polyRaw_peeledPath (PolyRaw.fst (α := Terminals) (β := List ArcState)) .snd)
  let r : Polynomial ℕ := Polynomial.X + 2 * Polynomial.X * Polynomial.X
  have h := PolyRaw.foldl hstep (Polynomial.X + 1 + 2 * r + 1 + (Polynomial.X + Polynomial.X *
      (2 * q.comp (Polynomial.X + 1 + r) + 1))) fun p K => by
    obtain ⟨c, S, Ps⟩ := p
    have h₀ := foldl_context (fun (c : Terminals) q => peel c.1 c.2 q) c K (S, Ps)
    beta_reduce at h₀ ⊢
    rw [h₀, len_pair]
    have h₁ := PolyRaw.length_le_encode_list K
    have h₂ := PolyRaw.length_le_encode_list S
    have h₃ := len_pair (c, S, Ps) K
    rw [len_pair c (S, Ps), len_pair S Ps] at h₃
    generalize (bitEncode ((c, S, Ps), K)).length = n at h₃ ⊢
    have h₄ : 2 * K.length * S.length ≤ 2 * n * n := Nat.mul_le_mul (by omega) (by omega)
    obtain ⟨h₅, h₆⟩ := length_foldl_peel_le c hq (n + 2 * n * n) K S Ps (by omega)
    have h₇ := eval_mono q (show 2 * (bitEncode c).length + 1 + (n + 2 * n * n) ≤
      n + 1 + (n + 2 * n * n) by omega)
    have h₈ : K.length * (2 * q.eval (2 * (bitEncode c).length + 1 + (n + 2 * n * n)) + 1) ≤
        n * (2 * q.eval (n + 1 + (n + 2 * n * n)) + 1) := Nat.mul_le_mul (by omega) (by omega)
    have h₉ := len_pair (K.foldl (fun q _ => peel c.1 c.2 q) (S, Ps)).1
      (K.foldl (fun q _ => peel c.1 c.2 q) (S, Ps)).2
    rw [Prod.mk.eta] at h₉
    rw [h₉]
    simp only [r, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_comp]
    omega
  exact (polyRaw_snd (polyRaw_snd (((hc.pair (hS.pair .nil)).pair hK).comp h))).congr fun a =>
    congrArg (fun p => p.2.2)
      (foldl_context (fun (c : Terminals) q => peel c.1 c.2 q) (c a) (K a) (S a, []))

/-! ### The whole program -/

theorem size_foldl_mul_le : ∀ (l : List ℕ) (d : ℕ),
    (l.foldl (fun d n => d * n) d).size ≤ d.size + (bitEncode l).length
  | [], d => by simp [len_nil]
  | n :: l, d => by
    have h₁ := size_foldl_mul_le l (d * n)
    have h₂ : (d * n).size ≤ d.size + n.size := by
      rw [Nat.size_le, pow_add]
      exact Nat.mul_lt_mul'' (Nat.lt_size_self d) (Nat.lt_size_self n)
    rw [List.foldl_cons, len_cons, length_bitEncode]
    omega

theorem polyRaw_commonDenominator {A : α → List RawArc} (hA : PolyRaw A) :
    PolyRaw (fun a => commonDenominator (A a)) := by
  have h : PolyRaw (fun p : ℕ × List ℕ => p.2.foldl (fun d n => d * n) p.1) :=
    PolyRaw.foldl (PolyRaw.natMul .fst .snd) Polynomial.X fun d l => by
      rw [Polynomial.eval_X, len_pair, length_bitEncode, length_bitEncode]
      exact (size_foldl_mul_le l d).trans (by omega)
  exact ((PolyRaw.const 1).pair (PolyRaw.listMap (h := fun a => (A a).flatMap fun a => a.2.2)
    (f := fun _ (c : ℕ × ℕ) => c.2)
    (PolyRaw.listFlatMap (f := fun _ (a : RawArc) => a.2.2) hA (polyRaw_snd (polyRaw_snd .snd)))
    (polyRaw_snd .snd))).comp h

theorem polyRaw_initialStates {A : α → List RawArc} (hA : PolyRaw A) :
    PolyRaw (fun a => initialStates (A a)) := by
  have ha : PolyRaw (fun q : List RawArc × (RawArc × ℕ) => q.2.1) := polyRaw_fst .snd
  have hA' : PolyRaw (fun q : (List RawArc × (RawArc × ℕ)) × (ℕ × ℕ) => q.1.1) := polyRaw_fst .fst
  have hc : PolyRaw (fun q : (List RawArc × (RawArc × ℕ)) × (ℕ × ℕ) => q.2) := .snd
  have hcosts : PolyRaw (fun q : List RawArc × (RawArc × ℕ) => q.2.1.2.2.map fun c =>
      c.1 * (commonDenominator q.1 / c.2) * (2 * q.1.length + 1)) :=
    PolyRaw.listMap (h := fun q : List RawArc × (RawArc × ℕ) => q.2.1.2.2)
      (f := fun q c => c.1 * (commonDenominator q.1 / c.2) * (2 * q.1.length + 1))
      (polyRaw_snd (polyRaw_snd ha))
      (PolyRaw.natMul (PolyRaw.natMul (polyRaw_fst hc)
        (PolyRaw.natDiv (polyRaw_commonDenominator hA') (polyRaw_snd hc)))
        (PolyRaw.natAdd (PolyRaw.natMul (.const 2) (hA'.comp .length)) (.const 1)))
  exact hA.comp (PolyRaw.listMapIdx (h := fun A : List RawArc => A)
    (f := fun (A : List RawArc) (p : RawArc × ℕ) => ((p.2, p.1.1, p.1.2.1,
      p.1.2.2.map fun c : ℕ × ℕ => c.1 * (commonDenominator A / c.2) * (2 * A.length + 1), 0) :
        ArcState)) .id
    ((polyRaw_snd .snd).pair ((polyRaw_fst ha).pair ((polyRaw_fst (polyRaw_snd ha)).pair
      (hcosts.pair (.const 0))))))

theorem polyRaw_flowValues {A : α → List RawArc} {P : α → List (List ℕ)} (hA : PolyRaw A)
    (hP : PolyRaw P) : PolyRaw (fun a => flowValues (A a).length (P a)) := by
  have h : PolyRaw (fun q : (α × ℕ) × List ℕ => decide (q.1.2 ∈ q.2)) :=
    polyRaw_mem (polyRaw_snd .fst) .snd
  have hP' : PolyRaw (fun q : α × ℕ => P q.1) := PolyRaw.fst.comp hP
  exact PolyRaw.listFlatMap (h := fun a => List.range (A a).length)
    (f := fun a e => ((P a).filter fun P => decide (e ∈ P)).map (fun _ => 1) ++
      ((P a).filter fun P => !decide (e ∈ P)).map fun _ => 0) (hA.comp .rangeLength)
    ((PolyRaw.listMap (f := fun _ _ => 1) (polyRaw_filter
      (p := fun (q : α × ℕ) P => decide (q.2 ∈ P)) hP' h) (.const 1)).append
        (PolyRaw.listMap (f := fun _ _ => 0) (polyRaw_filter
          (p := fun (q : α × ℕ) P => !decide (q.2 ∈ P)) hP' (h.boolOp (fun u _ => !u) h))
            (.const 0)))

theorem polyRaw_compute {s t : α → ℕ} {K : α → List Bool} {A : α → List RawArc} (hs : PolyRaw s)
    (ht : PolyRaw t) (hK : PolyRaw K) (hA : PolyRaw A) :
    PolyRaw (fun a => compute (s a) (t a) (K a) (A a)) := by
  have hc := hs.pair ht
  have h := polyRaw_foldl_peel hc (polyRaw_foldl_augment hc (polyRaw_initialStates hA) hK) hK
  exact (polyRaw_flowValues hA h).pair h

end MathlibExt.GameTheory.SymmetricNetworkCongestion.Internal
