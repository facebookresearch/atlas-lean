/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Internal.Diameter
import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Internal.Geometry
import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Internal.RawArith
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Tactic.Linarith

/-!
# FLIP DISTANCE OF POINT-SET TRIANGULATIONS belongs to NP

A certificate for an instance `i = (n, P, E₁, E₂, k)` is a pair `(U, S)` where `U : List ℕ` lists
all `n` vertices `0, …, n - 1` and `S : List (List (ℕ × ℕ))` is a nonempty list of at most `k + 1`
edge lists starting at `T₁ i` and ending at `T₂ i`. The check `check i (U, S)` verifies:

* `i` is well-formed: `P.length = n`, all points of `P` are pairwise distinct and no three are
  collinear (checked via exact integer cross products), `E₁` and `E₂` describe simple graphs on
  `Fin n` with no duplicate or reversed edges, and `0 < k`;
* `U` has `n` distinct entries below `n`, so it lists every vertex;
* `S` is nonempty of length at most `k + 1`, starts with the undirected edge set of `E₁` and ends
  with the undirected edge set of `E₂`, every `E ∈ S` is a triangulation of `P` (crossing-free and
  maximal by `isTriangulation_iff`), and consecutive entries of `S` differ by a single edge flip.

By `Internal.Diameter.exists_walk_le_sq`, every well-formed yes-instance admits a flip walk of
length at most `min k (n * n) ≤ n * n` with `n = P.length ≤ |x|`, giving a certificate of bit
length at most `30 * (|x| + 1) ^ 5`. The raw verifier `verify` checks `check` directly on framed
bit strings using `FrameLoop` and `Internal.RawArith` in polynomial time.

Source:
A. Lubiw and V. Pathak, *Flip Distance Between Two Triangulations of a Point-Set is NP-complete*,
arXiv:1205.2425v1 (2012), §2.1 (p. 3) and Theorem 2 (§3, p. 9) for NP membership, and §1.2 (p. 2)
crediting C. L. Lawson, *Software for C¹ surface interpolation*, in J. Rice, ed., *Mathematical
Software III*, Academic Press, New York (1977), pp. 161–194 (not read; unverified) for the
quadratic flip-distance bound. The certificate encoding and polynomial-time verifier below are
derived here.
-/

@[expose] public section

set_option autoImplicit false

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open ConstrainedTriangulation (coord point)
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Internal.RawArith
open MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Internal.Geometry
open MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Internal.Diameter

/-! ### Decoded certificate check -/

-- Certificate: vertex list `U` and nonempty flip sequence `S` of edge lists.
private abbrev Certificate := List ℕ × List (List (ℕ × ℕ))

-- Undirected edge equality on natural pairs.
private def edgeEq (e f : ℕ × ℕ) : Bool :=
  (decide (e.1 = f.1) && decide (e.2 = f.2)) || (decide (e.1 = f.2) && decide (e.2 = f.1))

-- Whether `{u, v}` appears in edge list `E` in either orientation.
private def hasEdge (E : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  E.any fun e => edgeEq e (u, v)

-- Every edge in `E` joins two distinct vertices below `n`.
private def edgeInRange (n : ℕ) (E : List (ℕ × ℕ)) : Bool :=
  E.all fun e => decide (e.1 < n) && decide (e.2 < n) && !decide (e.1 = e.2)

-- `E` describes a simple graph on `Fin n` with no repeated or reversed edges.
private def edgeListWF (n : ℕ) (E : List (ℕ × ℕ)) : Bool :=
  edgeInRange n E && listSuffixCheck (fun e rest => !hasEdge rest e.1 e.2) E

-- `E` and `E'` define the same undirected edge set.
private def edgeSetEq (E E' : List (ℕ × ℕ)) : Bool :=
  E.all (fun e => hasEdge E' e.1 e.2) && E'.all (fun e => hasEdge E e.1 e.2)

-- No two edges of `E` strictly cross on point list `P`.
private def noCrossList (P : List ((ℕ × ℕ) × (ℕ × ℕ))) (E : List (ℕ × ℕ)) : Bool :=
  E.all fun e₁ => E.all fun e₂ =>
    !crossesInt (coordOf (P.getD e₁.1 ((0, 0), (0, 0))))
      (coordOf (P.getD e₁.2 ((0, 0), (0, 0))))
      (coordOf (P.getD e₂.1 ((0, 0), (0, 0))))
      (coordOf (P.getD e₂.2 ((0, 0), (0, 0))))

-- Every non-edge `{u, v}` with `u, v ∈ U` crosses some edge of `E`.
private def maxList (P : List ((ℕ × ℕ) × (ℕ × ℕ))) (U : List ℕ) (E : List (ℕ × ℕ)) : Bool :=
  U.all fun u => U.all fun v =>
    decide (u = v) || hasEdge E u v ||
      E.any fun e =>
        crossesInt (coordOf (P.getD u ((0, 0), (0, 0))))
          (coordOf (P.getD v ((0, 0), (0, 0))))
          (coordOf (P.getD e.1 ((0, 0), (0, 0))))
          (coordOf (P.getD e.2 ((0, 0), (0, 0))))

-- `E` is a valid triangulation edge list for point list `P` with vertex list `U`.
private def isTriList (n : ℕ) (P : List ((ℕ × ℕ) × (ℕ × ℕ))) (U : List ℕ)
    (E : List (ℕ × ℕ)) : Bool :=
  edgeInRange n E && noCrossList P E && maxList P U E

-- `E'` is obtained from `E` by removing one undirected edge `e ∈ E` and adding `f ≠ e`.
private def isFlipList (E E' : List (ℕ × ℕ)) : Bool :=
  E.any fun e => E'.any fun f =>
    !edgeEq e f &&
    !hasEdge E' e.1 e.2 &&
    E.all (fun x => edgeEq x e || hasEdge E' x.1 x.2) &&
    E'.all (fun y => edgeEq y f || hasEdge E y.1 y.2)

-- Pairwise distinctness of points in `P`.
private def ptsDistinct (P : List ((ℕ × ℕ) × (ℕ × ℕ))) : Bool :=
  listSuffixCheck (fun a rest => rest.all fun b => !decide (coordOf a = coordOf b)) P

-- No three points in `P` are collinear.
private def ptsNoCollinear (P : List ((ℕ × ℕ) × (ℕ × ℕ))) : Bool :=
  listSuffixCheck (fun a r₁ =>
    listSuffixCheck (fun b r₂ =>
      r₂.all fun c => !decide (orientInt (coordOf a) (coordOf b) (coordOf c) = 0)) r₁) P

-- `U` lists `n` distinct vertices below `n`.
private def vertListOk (n : ℕ) (U : List ℕ) : Bool :=
  decide (U.length = n) &&
  U.all (fun a => decide (a < n)) &&
  listSuffixCheck (fun a rest => rest.all fun b => !decide (a = b)) U

-- Adjacent edge lists in `S` differ by a single edge flip.
private def stepsFlipOk (S : List (List (ℕ × ℕ))) : Bool :=
  listSuffixCheck (fun E rest => match rest with | [] => true | E' :: _ => isFlipList E E') S

-- Complete check on a decoded instance and certificate.
private def check (i : FlipDistancePointSetTriangulationInstance) (W : Certificate) : Bool :=
  let (n, P, E₁, E₂, k) := i
  let (U, S) := W
  decide (P.length = n) &&
  ptsDistinct P &&
  ptsNoCollinear P &&
  edgeListWF n E₁ &&
  edgeListWF n E₂ &&
  decide (0 < k) &&
  vertListOk n U &&
  decide (0 < S.length) &&
  !decide (k + 1 < S.length) &&
  edgeSetEq E₁ (S.headD []) &&
  edgeSetEq E₂ (S.getLastD []) &&
  S.all (isTriList n P U) &&
  stepsFlipOk S

/-! ### Bridges between integer checks, `SimpleGraph`, and planar geometry -/

private theorem hasEdge_iff {E : List (ℕ × ℕ)} {u v : ℕ} :
    hasEdge E u v = true ↔ (u, v) ∈ E ∨ (v, u) ∈ E := by
  simp only [hasEdge, edgeEq, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, b⟩, hab, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl hab
    · exact Or.inr hab
  · rintro (h | h)
    · exact ⟨(u, v), h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨(v, u), h, Or.inr ⟨rfl, rfl⟩⟩

private theorem edgeGraph_adj_iff {n : ℕ} {E : List (ℕ × ℕ)} {u v : Fin n} :
    (Cslib.Complexity.Karp.edgeGraph n E).Adj u v ↔ u ≠ v ∧ hasEdge E u.1 v.1 = true := by
  simp [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, hasEdge_iff]

private theorem edgeGraph_eq_of_edgeSetEq {n : ℕ} {E E' : List (ℕ × ℕ)}
    (h : edgeSetEq E E' = true) :
    Cslib.Complexity.Karp.edgeGraph n E = Cslib.Complexity.Karp.edgeGraph n E' := by
  simp only [edgeSetEq, Bool.and_eq_true, List.all_eq_true] at h
  ext u v
  rw [edgeGraph_adj_iff, edgeGraph_adj_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · intro he
    rcases hasEdge_iff.mp he with h1 | h1
    · exact h.1 _ h1
    · rw [hasEdge_iff] at *; exact (hasEdge_iff.mp (h.1 _ h1)).symm
  · intro he
    rcases hasEdge_iff.mp he with h1 | h1
    · exact h.2 _ h1
    · rw [hasEdge_iff] at *; exact (hasEdge_iff.mp (h.2 _ h1)).symm

private theorem coord_eq_coordOf {i : FlipDistancePointSetTriangulationInstance} (v : Fin i.1) :
    coord (pointSet i) v = coordOf (i.2.1.getD v.1 ((0, 0), (0, 0))) := rfl

private theorem orientInt_cast {i : FlipDistancePointSetTriangulationInstance} (a b c : Fin i.1) :
    (orientInt (coord (pointSet i) a) (coord (pointSet i) b) (coord (pointSet i) c) : ℝ) =
      Orient (point (pointSet i)) a b c := by
  rw [orient_point_eq_int i a b c, orientInt]

private theorem crossesInt_iff_crosses {i : FlipDistancePointSetTriangulationInstance}
    (a b c d : Fin i.1) :
    crossesInt (coord (pointSet i) a) (coord (pointSet i) b)
      (coord (pointSet i) c) (coord (pointSet i) d) = true ↔
      Crosses (point (pointSet i)) a b c d := by
  have hpos : ∀ u v w : Fin i.1,
      (0 < orientInt (coord (pointSet i) u) (coord (pointSet i) v) (coord (pointSet i) w)) ↔
        0 < Orient (point (pointSet i)) u v w := fun u v w => by
    rw [← orientInt_cast]; exact Int.cast_pos.symm
  have hneg : ∀ u v w : Fin i.1,
      (orientInt (coord (pointSet i) u) (coord (pointSet i) v) (coord (pointSet i) w) < 0) ↔
        Orient (point (pointSet i)) u v w < 0 := fun u v w => by
    rw [← orientInt_cast]; exact Int.cast_lt_zero.symm
  simp only [crossesInt, Crosses, Cslib.Algorithms.Lean.Geometry.Straddles,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, hpos, hneg]

private theorem edgeListWF_iff {n : ℕ} {E : List (ℕ × ℕ)} :
    edgeListWF n E = true ↔
      E.Nodup ∧ ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E := by
  simp only [edgeListWF, edgeInRange, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
    listSuffixCheck_eq_true_iff]
  constructor
  · rintro ⟨hrange, hsuf⟩
    have hpair : ∀ j k : ℕ, (hj : j < E.length) → (hk : k < E.length) → j < k →
        E[k] ≠ E[j] ∧ E[k] ≠ (E[j].2, E[j].1) := by
      intro j k hj hk hjk
      have h0 := hsuf j hj
      have hmem : E[k] ∈ E.drop (j + 1) := by
        have hk' : k - (j + 1) < (E.drop (j + 1)).length := by simp; omega
        have heq : (E.drop (j + 1))[k - (j + 1)] = E[k] := by simp; congr 1; omega
        rw [← heq]
        exact List.getElem_mem hk'
      have hnh : hasEdge (E.drop (j + 1)) E[j].1 E[j].2 ≠ true := by
        rw [h0]; decide
      refine ⟨fun h1 => hnh (hasEdge_iff.mpr (Or.inl (h1 ▸ hmem))),
        fun h2 => hnh (hasEdge_iff.mpr (Or.inr (h2 ▸ hmem)))⟩
    have hnod : E.Nodup := List.nodup_iff_injective_get.mpr fun j k hjk => by
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact (hpair j.1 k.1 j.2 k.2 hlt).1 (by simpa using hjk.symm)
      · exact (hpair k.1 j.1 k.2 j.2 hgt).1 (by simpa using hjk)
    refine ⟨hnod, ?_⟩
    intro e he
    have ⟨⟨h1, h2⟩, h3⟩ := hrange e he
    refine ⟨h1, h2, h3, fun hrev => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hrev
    rcases lt_trichotomy j k with hlt | rfl | hgt
    · exact (hpair j k hj hk hlt).2 hkeq
    · have : E[j].2 = E[j].1 := (congrArg Prod.fst hkeq).symm
      exact h3 this.symm
    · have hswap : E[j] = (E[k].2, E[k].1) :=
        Prod.ext (congrArg Prod.snd hkeq).symm (congrArg Prod.fst hkeq).symm
      exact (hpair k j hk hj hgt).2 hswap
  · rintro ⟨hnod, hall⟩
    refine ⟨fun e he => ?_, fun j hj => ?_⟩
    · have ⟨h1, h2, h3, _⟩ := hall e he
      exact ⟨⟨h1, h2⟩, h3⟩
    · by_contra hne
      have hhe : hasEdge (E.drop (j + 1)) E[j].1 E[j].2 = true := by
        cases hc : hasEdge (E.drop (j + 1)) E[j].1 E[j].2 with
        | true => rfl
        | false => exact absurd hc hne
      rcases hasEdge_iff.mp hhe with h1 | h1
      · obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem h1
        have hlen : j + 1 + k < E.length := by simp at hk; omega
        have heq : E[j + 1 + k] = E[j] := by simpa [List.getElem_drop] using hkeq
        have hinj := (List.nodup_iff_injective_get.mp hnod)
          (a₁ := ⟨j + 1 + k, hlen⟩) (a₂ := ⟨j, hj⟩) (by simpa using heq)
        have hval := congrArg Fin.val hinj
        dsimp only at hval
        omega
      · exact (hall E[j] (List.getElem_mem hj)).2.2.2 (List.mem_of_mem_drop h1)

private theorem isFlip_of_isFlipList {n : ℕ} {E E' : List (ℕ × ℕ)}
    (hr : edgeInRange n E = true) (hr' : edgeInRange n E' = true)
    (h : isFlipList E E' = true) :
    IsFlip (Cslib.Complexity.Karp.edgeGraph n E) (Cslib.Complexity.Karp.edgeGraph n E') := by
  simp only [edgeInRange, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not] at hr hr'
  simp only [isFlipList, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    List.all_eq_true, Bool.or_eq_true] at h
  obtain ⟨e, heE, f, hfE', ⟨⟨⟨hne, hnot⟩, hsub1⟩, hsub2⟩⟩ := h
  have ⟨⟨he1, he2⟩, hene⟩ := hr e heE
  have ⟨⟨hf1, hf2⟩, hfne⟩ := hr' f hfE'
  let eu : Fin n := ⟨e.1, he1⟩
  let ev : Fin n := ⟨e.2, he2⟩
  let fu : Fin n := ⟨f.1, hf1⟩
  let fv : Fin n := ⟨f.2, hf2⟩
  have he_mem : s(eu, ev) ∈ (Cslib.Complexity.Karp.edgeGraph n E).edgeSet := by
    rw [SimpleGraph.mem_edgeSet, edgeGraph_adj_iff]
    exact ⟨Fin.ne_of_val_ne hene, hasEdge_iff.mpr (Or.inl heE)⟩
  have hf_ne_e : s(fu, fv) ≠ s(eu, ev) := by
    intro hsym
    have h1 : edgeEq e f = true := by
      simp only [edgeEq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨(congrArg Fin.val h1).symm, (congrArg Fin.val h2).symm⟩
      · exact Or.inr ⟨(congrArg Fin.val h2).symm, (congrArg Fin.val h1).symm⟩
    rw [h1] at hne; exact absurd hne (by decide)
  refine ⟨s(eu, ev), he_mem, s(fu, fv), hf_ne_e, ?_⟩
  ext z
  induction z using Sym2.ind with
  | _ u v =>
    simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff,
      SimpleGraph.mem_edgeSet, edgeGraph_adj_iff]
    constructor
    · rintro ⟨huv, hhe'⟩
      by_cases hzf : s(u, v) = s(fu, fv)
      · exact Or.inl hzf
      · right
        refine ⟨⟨huv, ?_⟩, ?_⟩
        · have hin : (u.1, v.1) ∈ E' ∨ (v.1, u.1) ∈ E' := hasEdge_iff.mp hhe'
          have hnot_eq : ∀ p : ℕ × ℕ, (p = (u.1, v.1) ∨ p = (v.1, u.1)) → edgeEq p f ≠ true := by
            intro p hp heq
            apply hzf
            simp only [edgeEq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at heq
            rcases hp with rfl | rfl <;> rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext h1, Fin.ext h2⟩)
            · exact Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext h1, Fin.ext h2⟩)
            · exact Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext h2, Fin.ext h1⟩)
            · exact Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext h2, Fin.ext h1⟩)
          rcases hin with hmem | hmem
          · exact (hsub2 (u.1, v.1) hmem).resolve_left (hnot_eq _ (Or.inl rfl))
          · have h2 := (hsub2 (v.1, u.1) hmem).resolve_left (hnot_eq _ (Or.inr rfl))
            exact hasEdge_iff.mpr (hasEdge_iff.mp h2).symm
        · intro hze
          have hhe'' : hasEdge E' e.1 e.2 = true := by
            rcases Sym2.eq_iff.mp hze with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have hu : u.1 = e.1 := congrArg Fin.val h1
              have hv : v.1 = e.2 := congrArg Fin.val h2
              rwa [← hu, ← hv]
            · have hu : u.1 = e.2 := congrArg Fin.val h1
              have hv : v.1 = e.1 := congrArg Fin.val h2
              exact hasEdge_iff.mpr (by rw [← hu, ← hv]; exact (hasEdge_iff.mp hhe').symm)
          rw [hhe''] at hnot; exact absurd hnot (by decide)
    · rintro (hzf | ⟨⟨huv, hhe⟩, hze⟩)
      · rcases Sym2.eq_iff.mp hzf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨Fin.ne_of_val_ne hfne, hasEdge_iff.mpr (Or.inl hfE')⟩
        · exact ⟨(Fin.ne_of_val_ne hfne).symm, hasEdge_iff.mpr (Or.inr hfE')⟩
      · refine ⟨huv, ?_⟩
        have hnot_eq : ∀ p : ℕ × ℕ, (p = (u.1, v.1) ∨ p = (v.1, u.1)) → edgeEq p e ≠ true := by
          intro p hp heq
          apply hze
          simp only [edgeEq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at heq
          rcases hp with rfl | rfl <;> rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext h1, Fin.ext h2⟩)
          · exact Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext h1, Fin.ext h2⟩)
          · exact Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext h2, Fin.ext h1⟩)
          · exact Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext h2, Fin.ext h1⟩)
        rcases hasEdge_iff.mp hhe with hmem | hmem
        · exact (hsub1 (u.1, v.1) hmem).resolve_left (hnot_eq _ (Or.inl rfl))
        · have h2 := (hsub1 (v.1, u.1) hmem).resolve_left (hnot_eq _ (Or.inr rfl))
          exact hasEdge_iff.mpr (hasEdge_iff.mp h2).symm

/-! ### Soundness and completeness of `check` -/

private theorem check_sound {i : FlipDistancePointSetTriangulationInstance} {W : Certificate}
    (h : check i W = true) :
    WellFormed i ∧ FlipDistancePointSetTriangulationFeasible i := by
  obtain ⟨n, P, E₁, E₂, k⟩ := i
  obtain ⟨U, S⟩ := W
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, and_assoc] at h
  obtain ⟨hPlen, hPdist, hPnocol, hE₁wf, hE₂wf, hkpos, hUok, hSpos, hSlen,
    hShead, hSlast, hStri, hSsteps⟩ := h
  -- General position of `point (pointSet (n, P, E₁, E₂, k))`.
  have hcoord_inj : Function.Injective (coord (pointSet (n, P, E₁, E₂, k))) := by
    intro u v huv
    by_contra hne
    simp only [ptsDistinct, listSuffixCheck_eq_true_iff, List.all_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not] at hPdist
    have hlt : ∀ j l : ℕ, (hj : j < P.length) → (hl : l < P.length) → j < l →
        coordOf P[j] ≠ coordOf P[l] := by
      intro j l hj hl hjl
      have hl' : l - (j + 1) < (P.drop (j + 1)).length := by simp; omega
      have hmem : P[l] ∈ P.drop (j + 1) := by
        have heq : (P.drop (j + 1))[l - (j + 1)] = P[l] := by simp; congr 1; omega
        rw [← heq]; exact List.getElem_mem hl'
      exact hPdist j hj P[l] hmem
    have hu' : u.1 < P.length := hPlen ▸ u.2
    have hv' : v.1 < P.length := hPlen ▸ v.2
    have hceq : coordOf P[u.1] = coordOf P[v.1] := by
      rw [coord_eq_coordOf, coord_eq_coordOf] at huv
      change coordOf (P.getD u.1 ((0, 0), (0, 0))) = coordOf (P.getD v.1 ((0, 0), (0, 0))) at huv
      rwa [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hu', List.getElem?_eq_getElem hv',
        Option.getD_some, Option.getD_some] at huv
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h1 | h2
    · exact hlt u.1 v.1 hu' hv' h1 hceq
    · exact hlt v.1 u.1 hv' hu' h2 hceq.symm
  have hgp : GeneralPosition (point (pointSet (n, P, E₁, E₂, k))) := by
    refine ⟨fun u v h => hcoord_inj ?_, fun u v w huv hvw huw hcol => ?_⟩
    · have h1 : ((coord (pointSet (n, P, E₁, E₂, k)) u).1 : ℝ) =
          (coord (pointSet (n, P, E₁, E₂, k)) v).1 := congrArg Prod.fst h
      have h2 : ((coord (pointSet (n, P, E₁, E₂, k)) u).2 : ℝ) =
          (coord (pointSet (n, P, E₁, E₂, k)) v).2 := congrArg Prod.snd h
      exact Prod.ext (Int.cast_injective h1) (Int.cast_injective h2)
    · rw [collinear_iff_cross_eq_zero] at hcol
      have hzero : orientInt (coord (pointSet (n, P, E₁, E₂, k)) u)
          (coord (pointSet (n, P, E₁, E₂, k)) v) (coord (pointSet (n, P, E₁, E₂, k)) w) = 0 := by
        apply Int.cast_injective (α := ℝ)
        rw [orientInt_cast, Int.cast_zero]
        exact hcol
      simp only [ptsNoCollinear, listSuffixCheck_eq_true_iff, List.all_eq_true,
        Bool.not_eq_true', decide_eq_false_iff_not] at hPnocol
      have hord : ∀ a b c : ℕ, (ha : a < P.length) → (hb : b < P.length) → (hc : c < P.length) →
          a < b → b < c → orientInt (coordOf P[a]) (coordOf P[b]) (coordOf P[c]) ≠ 0 := by
        intro a b c ha hb hc hab hbc
        have hb' : b - (a + 1) < (P.drop (a + 1)).length := by simp; omega
        have hc' : c - (b + 1) < ((P.drop (a + 1)).drop (b - (a + 1) + 1)).length := by
          simp; omega
        have hdrop : (P.drop (a + 1)).drop (b - (a + 1) + 1) = P.drop (b + 1) := by
          rw [List.drop_drop]; congr 1; omega
        have hcmem : P[c] ∈ (P.drop (a + 1)).drop (b - (a + 1) + 1) := by
          rw [hdrop]
          have hc'' : c - (b + 1) < (P.drop (b + 1)).length := by simp; omega
          have heq : (P.drop (b + 1))[c - (b + 1)] = P[c] := by simp; congr 1; omega
          rw [← heq]; exact List.getElem_mem hc''
        have hneq := hPnocol a ha (b - (a + 1)) hb' P[c] hcmem
        have hpb : (P.drop (a + 1))[b - (a + 1)] = P[b] := by simp; congr 1; omega
        rwa [hpb] at hneq
      have hne_any : ∀ a b c : Fin n, a ≠ b → b ≠ c → a ≠ c →
          orientInt (coord (pointSet (n, P, E₁, E₂, k)) a)
            (coord (pointSet (n, P, E₁, E₂, k)) b)
            (coord (pointSet (n, P, E₁, E₂, k)) c) ≠ 0 := by
        have hlt3 : ∀ a b c : Fin n, a.1 < b.1 → b.1 < c.1 →
            orientInt (coord (pointSet (n, P, E₁, E₂, k)) a)
              (coord (pointSet (n, P, E₁, E₂, k)) b)
              (coord (pointSet (n, P, E₁, E₂, k)) c) ≠ 0 := fun a b c hab hbc => by
          have ha' : a.1 < P.length := hPlen ▸ a.2
          have hb' : b.1 < P.length := hPlen ▸ b.2
          have hc' : c.1 < P.length := hPlen ▸ c.2
          rw [coord_eq_coordOf, coord_eq_coordOf, coord_eq_coordOf]
          change orientInt (coordOf (P.getD a.1 ((0, 0), (0, 0))))
            (coordOf (P.getD b.1 ((0, 0), (0, 0))))
            (coordOf (P.getD c.1 ((0, 0), (0, 0)))) ≠ 0
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem ha', List.getElem?_eq_getElem hb',
            List.getElem?_eq_getElem hc', Option.getD_some, Option.getD_some, Option.getD_some]
          exact hord a.1 b.1 c.1 ha' hb' hc' hab hbc
        have hswap12 : ∀ x y z : ℤ × ℤ, orientInt y x z = -orientInt x y z := by
          intro x y z; dsimp only [orientInt]; ring
        have hswap23 : ∀ x y z : ℤ × ℤ, orientInt x z y = -orientInt x y z := by
          intro x y z; dsimp only [orientInt]; ring
        intro a b c hab hbc hac
        have h1 := Fin.val_ne_of_ne hab
        have h2 := Fin.val_ne_of_ne hbc
        have h3 := Fin.val_ne_of_ne hac
        rcases lt_or_gt_of_ne h1 with hab' | hba'
        · rcases lt_or_gt_of_ne h2 with hbc' | hcb'
          · exact hlt3 a b c hab' hbc'
          · rcases lt_or_gt_of_ne h3 with hac' | hca'
            · rw [hswap23]; exact neg_ne_zero.mpr (hlt3 a c b hac' hcb')
            · rw [hswap23, hswap12]; exact neg_ne_zero.mpr (neg_ne_zero.mpr (hlt3 c a b hca' hab'))
        · rcases lt_or_gt_of_ne h3 with hac' | hca'
          · rw [hswap12]; exact neg_ne_zero.mpr (hlt3 b a c hba' hac')
          · rcases lt_or_gt_of_ne h2 with hbc' | hcb'
            · rw [hswap12, hswap23]; exact neg_ne_zero.mpr (neg_ne_zero.mpr (hlt3 b c a hbc' hca'))
            · rw [hswap23, hswap12, hswap23]
              exact neg_ne_zero.mpr (neg_ne_zero.mpr (neg_ne_zero.mpr (hlt3 c b a hcb' hba')))
      exact hne_any u v w huv hvw huw hzero
  -- `U` lists every vertex `< n`.
  have hUall : ∀ a < n, a ∈ U := by
    simp only [vertListOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      listSuffixCheck_eq_true_iff, Bool.not_eq_true', decide_eq_false_iff_not] at hUok
    obtain ⟨⟨hUlen, hUlt⟩, hUsuf⟩ := hUok
    have hUnod : U.Nodup := List.nodup_iff_injective_get.mpr fun j l hjl => by
      by_contra hne
      have hlt : ∀ a b : ℕ, (ha : a < U.length) → (hb : b < U.length) → a < b → U[a] ≠ U[b] := by
        intro a b ha hb hab
        have hb' : b - (a + 1) < (U.drop (a + 1)).length := by simp; omega
        have hmem : U[b] ∈ U.drop (a + 1) := by
          have heq : (U.drop (a + 1))[b - (a + 1)] = U[b] := by simp; congr 1; omega
          rw [← heq]; exact List.getElem_mem hb'
        exact hUsuf a ha U[b] hmem
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h1 | h2
      · exact hlt j.1 l.1 j.2 l.2 h1 (by simpa using hjl)
      · exact hlt l.1 j.1 l.2 j.2 h2 (by simpa using hjl.symm)
    intro a ha
    have hsub := List.subperm_of_subset hUnod fun x hx => List.mem_range.mpr (hUlt x hx)
    exact (hsub.perm_of_length_le (by simp [hUlen])).mem_iff.mpr (List.mem_range.mpr ha)
  -- Every `E ∈ S` is a triangulation.
  have hE_tri : ∀ E ∈ S, edgeInRange n E = true ∧
      IsTriangulation (n, P, E₁, E₂, k) (Cslib.Complexity.Karp.edgeGraph n E) := by
    intro E hES
    have hte := List.all_eq_true.mp hStri E hES
    simp only [isTriList, Bool.and_eq_true] at hte
    obtain ⟨⟨hr, hnc⟩, hmx⟩ := hte
    refine ⟨hr, (isTriangulation_iff hgp _).mpr ⟨?_, ?_⟩⟩
    · intro u v x y huv hxy hcr
      rw [edgeGraph_adj_iff] at huv hxy
      have hcr_b := (crossesInt_iff_crosses u v x y).mpr hcr
      simp only [noCrossList, List.all_eq_true, Bool.not_eq_true'] at hnc
      have hsym_cr : ∀ a b c d : ℤ × ℤ,
          crossesInt a b c d = true →
            crossesInt b a c d = true ∧ crossesInt a b d c = true := by
        intro a b c d h0
        have hsw : ∀ p q r : ℤ × ℤ, orientInt q p r = -orientInt p q r := by
          intro p q r; dsimp only [orientInt]; ring
        simp only [crossesInt, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h0 ⊢
        rw [hsw a b c, hsw a b d, hsw c d a, hsw c d b]
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · rcases h0.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact Or.inr ⟨h2, h1⟩; exact Or.inl ⟨h2, h1⟩]
        · rcases h0.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            [exact Or.inr ⟨by linarith, by linarith⟩; exact Or.inl ⟨by linarith, by linarith⟩]
        · rcases h0.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            [exact Or.inr ⟨by linarith, by linarith⟩; exact Or.inl ⟨by linarith, by linarith⟩]
        · rcases h0.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact Or.inr ⟨h2, h1⟩; exact Or.inl ⟨h2, h1⟩]
      rcases hasEdge_iff.mp huv.2 with he1 | he1 <;> rcases hasEdge_iff.mp hxy.2 with he2 | he2
      · have h0 : crossesInt (coord (pointSet (n, P, E₁, E₂, k)) u)
            (coord (pointSet (n, P, E₁, E₂, k)) v)
            (coord (pointSet (n, P, E₁, E₂, k)) x)
            (coord (pointSet (n, P, E₁, E₂, k)) y) = false := hnc (u.1, v.1) he1 (x.1, y.1) he2
        rw [hcr_b] at h0; exact Bool.false_ne_true h0.symm
      · have h0 : crossesInt (coord (pointSet (n, P, E₁, E₂, k)) u)
            (coord (pointSet (n, P, E₁, E₂, k)) v)
            (coord (pointSet (n, P, E₁, E₂, k)) y)
            (coord (pointSet (n, P, E₁, E₂, k)) x) = false := hnc (u.1, v.1) he1 (y.1, x.1) he2
        rw [(hsym_cr _ _ _ _ hcr_b).2] at h0; exact Bool.false_ne_true h0.symm
      · have h0 : crossesInt (coord (pointSet (n, P, E₁, E₂, k)) v)
            (coord (pointSet (n, P, E₁, E₂, k)) u)
            (coord (pointSet (n, P, E₁, E₂, k)) x)
            (coord (pointSet (n, P, E₁, E₂, k)) y) = false := hnc (v.1, u.1) he1 (x.1, y.1) he2
        rw [(hsym_cr _ _ _ _ hcr_b).1] at h0; exact Bool.false_ne_true h0.symm
      · have h0 : crossesInt (coord (pointSet (n, P, E₁, E₂, k)) v)
            (coord (pointSet (n, P, E₁, E₂, k)) u)
            (coord (pointSet (n, P, E₁, E₂, k)) y)
            (coord (pointSet (n, P, E₁, E₂, k)) x) = false := hnc (v.1, u.1) he1 (y.1, x.1) he2
        rw [(hsym_cr _ _ _ _ (hsym_cr _ _ _ _ hcr_b).1).2] at h0; exact Bool.false_ne_true h0.symm
    · intro u v huv hna
      simp only [maxList, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        List.any_eq_true] at hmx
      have h0 := hmx u.1 (hUall u.1 u.2) v.1 (hUall v.1 v.2)
      have hne_val : u.1 ≠ v.1 := Fin.val_ne_of_ne huv
      have hnot_he : hasEdge E u.1 v.1 ≠ true := fun hh => hna (edgeGraph_adj_iff.mpr ⟨huv, hh⟩)
      have hcr_ex : ∃ e ∈ E, crossesInt (coordOf (P.getD u.1 ((0, 0), (0, 0))))
          (coordOf (P.getD v.1 ((0, 0), (0, 0))))
          (coordOf (P.getD e.1 ((0, 0), (0, 0))))
          (coordOf (P.getD e.2 ((0, 0), (0, 0)))) = true := by
        rcases h0 with (heq | hhe) | hex
        · exact (hne_val heq).elim
        · exact (hnot_he hhe).elim
        · exact hex
      obtain ⟨e, heE, hcr_b⟩ := hcr_ex
      simp only [edgeInRange, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        Bool.not_eq_true', decide_eq_false_iff_not] at hr
      have ⟨⟨he1, he2⟩, hene⟩ := hr e heE
      refine ⟨⟨e.1, he1⟩, ⟨e.2, he2⟩,
        edgeGraph_adj_iff.mpr ⟨Fin.ne_of_val_ne hene, hasEdge_iff.mpr (Or.inl heE)⟩, ?_⟩
      exact (crossesInt_iff_crosses u v ⟨e.1, he1⟩ ⟨e.2, he2⟩).mp hcr_b
  -- Build the walk along `S`.
  cases S with
  | nil => simp at hSpos
  | cons E₀ S' =>
    have hT₁_eq : T₁ (n, P, E₁, E₂, k) = Cslib.Complexity.Karp.edgeGraph n E₀ :=
      edgeGraph_eq_of_edgeSetEq hShead
    have hT₂_eq : T₂ (n, P, E₁, E₂, k) =
        Cslib.Complexity.Karp.edgeGraph n ((E₀ :: S').getLast (List.cons_ne_nil _ _)) := by
      have hl : ∀ (a : List (ℕ × ℕ)) (as : List (List (ℕ × ℕ))),
          (a :: as).getLastD [] = (a :: as).getLast (List.cons_ne_nil _ _) := by
        intro a as
        induction as generalizing a with
        | nil => rfl
        | cons x xs ih => simpa using ih x
      rw [hl E₀ S'] at hSlast
      exact edgeGraph_eq_of_edgeSetEq hSlast
    have hT₁_tri : IsTriangulation (n, P, E₁, E₂, k) (T₁ (n, P, E₁, E₂, k)) := by
      rw [hT₁_eq]; exact (hE_tri E₀ (by simp)).2
    have hT₂_tri : IsTriangulation (n, P, E₁, E₂, k) (T₂ (n, P, E₁, E₂, k)) := by
      rw [hT₂_eq]; exact (hE_tri _ (List.getLast_mem _)).2
    have hwf : WellFormed (n, P, E₁, E₂, k) :=
      ⟨hPlen, hcoord_inj, hgp.2, edgeListWF_iff.mp hE₁wf, edgeListWF_iff.mp hE₂wf,
        hT₁_tri, hT₂_tri, hkpos⟩
    -- Inductive walk construction on `E₀ :: S'`.
    have hwalk : ∀ (a : List (ℕ × ℕ)) (as : List (List (ℕ × ℕ))),
        (∀ E ∈ a :: as, edgeInRange n E = true ∧
          IsTriangulation (n, P, E₁, E₂, k) (Cslib.Complexity.Karp.edgeGraph n E)) →
        stepsFlipOk (a :: as) = true →
        ∃ p : (flipGraph (n, P, E₁, E₂, k)).Walk
          (Cslib.Complexity.Karp.edgeGraph n a)
          (Cslib.Complexity.Karp.edgeGraph n ((a :: as).getLast (List.cons_ne_nil _ _))),
          p.length ≤ as.length := by
      intro a as
      induction as generalizing a with
      | nil =>
        intro _ _
        exact ⟨SimpleGraph.Walk.nil, le_rfl⟩
      | cons b bs ih =>
        intro htr hst
        have hst' : isFlipList a b = true ∧ stepsFlipOk (b :: bs) = true := by
          simpa [stepsFlipOk, listSuffixCheck] using hst
        have hfl := isFlip_of_isFlipList (htr a (by simp)).1 (htr b (by simp)).1 hst'.1
        have hne_ab :
            Cslib.Complexity.Karp.edgeGraph n a ≠ Cslib.Complexity.Karp.edgeGraph n b := by
          intro heq
          have hfl0 := hst'.1
          simp only [isFlipList, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hfl0
          obtain ⟨e₀, he₀, _, _, ⟨⟨⟨_, hnot⟩, _⟩, _⟩⟩ := hfl0
          have hr_a := (htr a (by simp)).1
          simp only [edgeInRange, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
            Bool.not_eq_true', decide_eq_false_iff_not] at hr_a
          have ⟨⟨h1, h2⟩, h3⟩ := hr_a e₀ he₀
          have hadj_a : (Cslib.Complexity.Karp.edgeGraph n a).Adj ⟨e₀.1, h1⟩ ⟨e₀.2, h2⟩ :=
            edgeGraph_adj_iff.mpr ⟨Fin.ne_of_val_ne h3, hasEdge_iff.mpr (Or.inl he₀)⟩
          rw [heq, edgeGraph_adj_iff] at hadj_a
          rw [hadj_a.2] at hnot; exact absurd hnot (by decide)
        have hadj : (flipGraph (n, P, E₁, E₂, k)).Adj
            (Cslib.Complexity.Karp.edgeGraph n a) (Cslib.Complexity.Karp.edgeGraph n b) := by
          refine ⟨hne_ab, Or.inl ⟨(htr a (by simp)).2, (htr b (by simp)).2, hfl⟩⟩
        obtain ⟨p, hplen⟩ := ih b (fun E hE => htr E (List.mem_cons_of_mem a hE)) hst'.2
        refine ⟨SimpleGraph.Walk.cons hadj p, ?_⟩
        change p.length + 1 ≤ bs.length + 1
        omega
    obtain ⟨p, hplen⟩ := hwalk E₀ S' hE_tri hSsteps
    refine ⟨hwf, ?_⟩
    dsimp only [FlipDistancePointSetTriangulationFeasible]
    rw [hT₁_eq, hT₂_eq]
    exact ⟨p, by simp only [List.length_cons] at hSlen; omega⟩

-- Canonical edge list of a `SimpleGraph (Fin n)`: pairs `(u, v)` with `u < v` and `T.Adj u v`.
private def graphEdges {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] : List (ℕ × ℕ) :=
  ((List.range n).flatMap fun u =>
    (List.range n).filterMap fun v =>
      if h : u < v ∧ v < n then
        if T.Adj ⟨u, lt_trans h.1 h.2⟩ ⟨v, h.2⟩ then some (u, v) else none
      else none)

private theorem mem_graphEdges {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    {u v : ℕ} :
    (u, v) ∈ graphEdges T ↔ ∃ (hu : u < n) (hv : v < n), u < v ∧ T.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  simp only [graphEdges, List.mem_flatMap, List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨a, ha, b, hb, hcond⟩
    split_ifs at hcond with h1 h2
    · injection hcond with hp
      injection hp with hpa hpb
      subst hpa; subst hpb
      exact ⟨ha, hb, h1.1, h2⟩
  · rintro ⟨hu, hv, huv, hadj⟩
    refine ⟨u, hu, v, hv, ?_⟩
    simp [huv, hv, hadj]

private theorem graphEdges_length_le {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] :
    (graphEdges T).length ≤ n * n := by
  have hfm : ∀ (L : List ℕ) (f : ℕ → List (ℕ × ℕ)), (∀ x ∈ L, (f x).length ≤ n) →
      (L.flatMap f).length ≤ L.length * n := by
    intro L f hf
    induction L with
    | nil => simp
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
      have h1 := hf x (by simp)
      have h2 := ih (fun y hy => hf y (by simp [hy]))
      omega
  have h1 := hfm (List.range n)
    (fun u => (List.range n).filterMap fun v =>
      if h : u < v ∧ v < n then
        if T.Adj ⟨u, lt_trans h.1 h.2⟩ ⟨v, h.2⟩ then some (u, v) else none
      else none)
    fun u _ => (List.length_filterMap_le _ _).trans (by rw [List.length_range])
  rw [List.length_range] at h1
  exact h1

private theorem graphEdges_inRange {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] :
    edgeInRange n (graphEdges T) = true := by
  simp only [edgeInRange, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not]
  rintro ⟨u, v⟩ hmem
  obtain ⟨hu, hv, huv, _⟩ := (mem_graphEdges T).mp hmem
  exact ⟨⟨hu, hv⟩, Nat.ne_of_lt huv⟩

private theorem edgeGraph_graphEdges {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] :
    Cslib.Complexity.Karp.edgeGraph n (graphEdges T) = T := by
  ext u v
  rw [edgeGraph_adj_iff, hasEdge_iff, mem_graphEdges, mem_graphEdges]
  constructor
  · rintro ⟨_, ⟨_, _, _, hadj⟩ | ⟨_, _, _, hadj⟩⟩
    · exact hadj
    · exact hadj.symm
  · intro hadj
    have hne : u ≠ v := T.ne_of_adj hadj
    refine ⟨hne, ?_⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact Or.inl ⟨u.2, v.2, hlt, hadj⟩
    · exact Or.inr ⟨v.2, u.2, hgt, hadj.symm⟩

-- On triangulations, `IsFlip` is symmetric and produces `isFlipList = true`.
private theorem isFlipList_of_flipGraph_adj {i : FlipDistancePointSetTriangulationInstance}
    {T T' : SimpleGraph (Fin i.1)} [DecidableRel T.Adj] [DecidableRel T'.Adj]
    (hadj : (flipGraph i).Adj T T') :
    isFlipList (graphEdges T) (graphEdges T') = true := by
  have hflip_symm : ∀ {A B : SimpleGraph (Fin i.1)},
      IsTriangulation i A → IsTriangulation i B → IsFlip A B →
      ∃ e ∈ A.edgeSet, ∃ f ∈ B.edgeSet, f ≠ e ∧ e ∉ B.edgeSet ∧
        (∀ x ∈ A.edgeSet, x = e ∨ x ∈ B.edgeSet) ∧
        (∀ y ∈ B.edgeSet, y = f ∨ y ∈ A.edgeSet) := by
    intro A B hA hB ⟨e, heA, f, hfe, hset⟩
    have hfB : f ∈ B.edgeSet := by rw [hset]; simp
    have henotB : e ∉ B.edgeSet := by rw [hset]; simp [hfe.symm]
    refine ⟨e, heA, f, hfB, hfe, henotB, fun x hx => ?_, fun y hy => ?_⟩
    · by_cases hxe : x = e
      · exact Or.inl hxe
      · right; rw [hset]; exact Or.inr ⟨hx, hxe⟩
    · rw [hset] at hy
      rcases hy with rfl | ⟨hyA, _⟩
      · exact Or.inl rfl
      · exact Or.inr hyA
  have hdir : ∃ e ∈ T.edgeSet, ∃ f ∈ T'.edgeSet, f ≠ e ∧ e ∉ T'.edgeSet ∧
      (∀ x ∈ T.edgeSet, x = e ∨ x ∈ T'.edgeSet) ∧
      (∀ y ∈ T'.edgeSet, y = f ∨ y ∈ T.edgeSet) := by
    rcases hadj.2 with ⟨hT, hT', hfl⟩ | ⟨hT', hT, hfl⟩
    · exact hflip_symm hT hT' hfl
    · obtain ⟨f, hfT', e, heT, hef, hfnotT, hsub1, hsub2⟩ := hflip_symm hT' hT hfl
      -- Since `T` is maximal and `e ∈ T`, we must have `e ∉ T'` (else `T ⊆ T'` with `f ∈ T' \ T`,
      -- contradicting maximality of `T`).
      have henotT' : e ∉ T'.edgeSet := by
        intro heT'
        have hle : T ≤ T' := fun u v huv => by
          rcases hsub2 s(u, v) huv with heq | hmem
          · rwa [← SimpleGraph.mem_edgeSet, heq]
          · exact hmem
        have heq := hT.eq_of_le hT'.prop hle
        rw [heq] at hfnotT
        exact hfnotT hfT'
      exact ⟨e, heT, f, hfT', hef.symm, henotT', hsub2, hsub1⟩
  obtain ⟨e, heT, f, hfT', hfe, henotT', hsub1, hsub2⟩ := hdir
  have hmem_pair : ∀ (G : SimpleGraph (Fin i.1)) [DecidableRel G.Adj] (z : Sym2 (Fin i.1)),
      z ∈ G.edgeSet → ∃ p ∈ graphEdges G, ∃ (h1 : p.1 < i.1) (h2 : p.2 < i.1),
        z = s(⟨p.1, h1⟩, ⟨p.2, h2⟩) := by
    intro G _ z hz
    induction z using Sym2.ind with
    | _ u v =>
      have hadjG : G.Adj u v := hz
      have hne : u ≠ v := G.ne_of_adj hadjG
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact ⟨(u.1, v.1), (mem_graphEdges G).mpr ⟨u.2, v.2, hlt, hadjG⟩, u.2, v.2, rfl⟩
      · exact ⟨(v.1, u.1), (mem_graphEdges G).mpr ⟨v.2, u.2, hgt, hadjG.symm⟩, v.2, u.2,
          Sym2.eq_swap⟩
  obtain ⟨pe, hpe, hpe1, hpe2, hze⟩ := hmem_pair T e heT
  obtain ⟨pf, hpf, hpf1, hpf2, hzf⟩ := hmem_pair T' f hfT'
  have hhas_iff : ∀ (G : SimpleGraph (Fin i.1)) [DecidableRel G.Adj] (u v : Fin i.1),
      hasEdge (graphEdges G) u.1 v.1 = true ↔ G.Adj u v := by
    intro G _ u v
    have h1 := congrArg (fun H => H.Adj u v) (edgeGraph_graphEdges G)
    rw [← h1, edgeGraph_adj_iff]
    exact ⟨fun hh => ⟨by
      intro heq; subst heq
      rcases hasEdge_iff.mp hh with hm | hm <;>
        obtain ⟨_, _, hlt, _⟩ := (mem_graphEdges G).mp hm <;> exact Nat.lt_irrefl _ hlt, hh⟩,
      fun hh => hh.2⟩
  simp only [isFlipList, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    List.all_eq_true, Bool.or_eq_true]
  refine ⟨pe, hpe, pf, hpf, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
  · cases hc : edgeEq pe pf with
    | false => rfl
    | true =>
      exfalso; apply hfe; rw [hze, hzf]
      simp only [edgeEq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
      rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext h1.symm, Fin.ext h2.symm⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext h2.symm, Fin.ext h1.symm⟩)
  · cases hc : hasEdge (graphEdges T') pe.1 pe.2 with
    | false => rfl
    | true =>
      exfalso; apply henotT'; rw [hze]
      exact (hhas_iff T' ⟨pe.1, hpe1⟩ ⟨pe.2, hpe2⟩).mp hc
  · intro x hx
    obtain ⟨hx1, hx2, _, hxT⟩ := (mem_graphEdges T).mp hx
    rcases hsub1 s(⟨x.1, hx1⟩, ⟨x.2, hx2⟩) hxT with hxe | hxT'
    · left; rw [hze] at hxe
      simp only [edgeEq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      rcases Sym2.eq_iff.mp hxe with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩
      · exact Or.inr ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩
    · exact Or.inr ((hhas_iff T' ⟨x.1, hx1⟩ ⟨x.2, hx2⟩).mpr hxT')
  · intro y hy
    obtain ⟨hy1, hy2, _, hyT'⟩ := (mem_graphEdges T').mp hy
    rcases hsub2 s(⟨y.1, hy1⟩, ⟨y.2, hy2⟩) hyT' with hyf | hyT
    · left; rw [hzf] at hyf
      simp only [edgeEq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      rcases Sym2.eq_iff.mp hyf with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩
      · exact Or.inr ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩
    · exact Or.inr ((hhas_iff T ⟨y.1, hy1⟩ ⟨y.2, hy2⟩).mpr hyT)

-- Convert a flip-graph walk to the certificate edge-list sequence.
open Classical in
private noncomputable def walkSeq {i : FlipDistancePointSetTriangulationInstance}
    {A B : SimpleGraph (Fin i.1)} :
    (flipGraph i).Walk A B → List (List (ℕ × ℕ))
  | .nil => [graphEdges A]
  | .cons _ p => graphEdges A :: walkSeq p

open Classical in
private theorem walkSeq_length {i : FlipDistancePointSetTriangulationInstance}
    {A B : SimpleGraph (Fin i.1)} (p : (flipGraph i).Walk A B) :
    (walkSeq p).length = p.length + 1 := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [walkSeq, ih]

open Classical in
private theorem walkSeq_headD {i : FlipDistancePointSetTriangulationInstance}
    {A B : SimpleGraph (Fin i.1)} (p : (flipGraph i).Walk A B) :
    (walkSeq p).headD [] = graphEdges A := by
  cases p <;> rfl

open Classical in
private theorem walkSeq_getLastD {i : FlipDistancePointSetTriangulationInstance}
    {A B : SimpleGraph (Fin i.1)} (p : (flipGraph i).Walk A B) :
    (walkSeq p).getLastD [] = graphEdges B := by
  induction p with
  | nil => rfl
  | cons _ q ih =>
    have hne : walkSeq q ≠ [] := by
      cases q <;> simp [walkSeq]
    simp only [walkSeq]
    cases hs : walkSeq q with
    | nil => exact (hne hs).elim
    | cons y ys => simpa [hs] using ih

open Classical in
private theorem walkSeq_all_tri {i : FlipDistancePointSetTriangulationInstance}
    {A B : SimpleGraph (Fin i.1)} (hA : IsTriangulation i A)
    (p : (flipGraph i).Walk A B) :
    ∀ E ∈ walkSeq p, ∃ T : SimpleGraph (Fin i.1), IsTriangulation i T ∧ E = graphEdges T := by
  induction p with
  | nil =>
    intro E hE
    simp only [walkSeq, List.mem_singleton] at hE
    exact ⟨_, hA, hE⟩
  | @cons X Y Z hadj q ih =>
    intro E hE
    have hY : IsTriangulation i Y := by
      rcases hadj.2 with ⟨_, h, _⟩ | ⟨h, _, _⟩ <;> exact h
    simp only [walkSeq, List.mem_cons] at hE
    rcases hE with rfl | hmem
    · exact ⟨X, hA, rfl⟩
    · exact ih hY E hmem

open Classical in
private theorem walkSeq_stepsFlipOk {i : FlipDistancePointSetTriangulationInstance}
    {A B : SimpleGraph (Fin i.1)} (p : (flipGraph i).Walk A B) :
    stepsFlipOk (walkSeq p) = true := by
  induction p with
  | nil => rfl
  | @cons X Y Z hadj q ih =>
    cases q with
    | nil =>
      simp only [walkSeq, stepsFlipOk, listSuffixCheck, Bool.and_true]
      exact isFlipList_of_flipGraph_adj hadj
    | cons h2 q' =>
      simp only [walkSeq, stepsFlipOk, listSuffixCheck, Bool.and_eq_true] at ih ⊢
      exact ⟨isFlipList_of_flipGraph_adj hadj, ih⟩

open Classical in
private theorem check_complete {i : FlipDistancePointSetTriangulationInstance}
    (hw : WellFormed i) (p : (flipGraph i).Walk (T₁ i) (T₂ i)) (hplen : p.length ≤ i.2.2.2.2) :
    check i (List.range i.1, walkSeq p) = true := by
  obtain ⟨n, P, E₁, E₂, k⟩ := i
  have hgp := generalPosition_of_wellFormed hw
  obtain ⟨hPlen, hcoord_inj, hcol, hE₁wf, hE₂wf, hT₁, hT₂, hkpos⟩ := hw
  dsimp only at hPlen hkpos hplen
  have h1 : decide (P.length = n) = true := decide_eq_true hPlen
  have h2 : ptsDistinct P = true := by
    simp only [ptsDistinct, listSuffixCheck_eq_true_iff, List.all_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not]
    intro j hj x hx
    obtain ⟨l, hl, hleq⟩ := List.getElem_of_mem hx
    have hl' : j + 1 + l < P.length := by simp at hl; omega
    have hx' : x = P[j + 1 + l] := by simpa [List.getElem_drop] using hleq.symm
    rw [hx']
    intro hceq
    have hu : coord (pointSet (n, P, E₁, E₂, k)) ⟨j, hPlen ▸ hj⟩ =
        coord (pointSet (n, P, E₁, E₂, k)) ⟨j + 1 + l, hPlen ▸ hl'⟩ := by
      rw [coord_eq_coordOf, coord_eq_coordOf]
      change coordOf (P.getD j ((0, 0), (0, 0))) = coordOf (P.getD (j + 1 + l) ((0, 0), (0, 0)))
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hl',
        Option.getD_some, Option.getD_some]
      exact hceq
    have heq := congrArg Fin.val (hcoord_inj hu)
    dsimp only at heq
    omega
  have h3 : ptsNoCollinear P = true := by
    simp only [ptsNoCollinear, listSuffixCheck_eq_true_iff, List.all_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not]
    intro a ha b hb c hc hzero
    obtain ⟨l, hl, hleq⟩ := List.getElem_of_mem hc
    have hblt : a + 1 + b < P.length := by simp at hb; omega
    have hclt : a + 1 + b + 1 + l < P.length := by simp at hl; omega
    have hpb : (P.drop (a + 1))[b] = P[a + 1 + b] := by simp
    have hpc : c = P[a + 1 + b + 1 + l] := by
      rw [← hleq, List.getElem_drop, List.getElem_drop]
      congr 1; omega
    rw [hpb, hpc] at hzero
    let u : Fin n := ⟨a, hPlen ▸ ha⟩
    let v : Fin n := ⟨a + 1 + b, hPlen ▸ hblt⟩
    let w : Fin n := ⟨a + 1 + b + 1 + l, hPlen ▸ hclt⟩
    have huv : u ≠ v := Fin.ne_of_val_ne (by dsimp only [u, v]; omega)
    have hvw : v ≠ w := Fin.ne_of_val_ne (by dsimp only [v, w]; omega)
    have huw : u ≠ w := Fin.ne_of_val_ne (by dsimp only [u, w]; omega)
    have hcol' : Orient (point (pointSet (n, P, E₁, E₂, k))) u v w = 0 := by
      rw [← orientInt_cast]
      have h0 : orientInt (coord (pointSet (n, P, E₁, E₂, k)) u)
          (coord (pointSet (n, P, E₁, E₂, k)) v)
          (coord (pointSet (n, P, E₁, E₂, k)) w) = 0 := by
        rw [coord_eq_coordOf, coord_eq_coordOf, coord_eq_coordOf]
        change orientInt (coordOf (P.getD a ((0, 0), (0, 0))))
          (coordOf (P.getD (a + 1 + b) ((0, 0), (0, 0))))
          (coordOf (P.getD (a + 1 + b + 1 + l) ((0, 0), (0, 0)))) = 0
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hblt,
          List.getElem?_eq_getElem hclt, Option.getD_some, Option.getD_some, Option.getD_some]
        exact hzero
      rw [h0, Int.cast_zero]
    exact hcol u v w huv hvw huw ((collinear_iff_cross_eq_zero _ _ _).mpr hcol')
  have h4 : edgeListWF n E₁ = true := edgeListWF_iff.mpr hE₁wf
  have h5 : edgeListWF n E₂ = true := edgeListWF_iff.mpr hE₂wf
  have h6 : decide (0 < k) = true := decide_eq_true hkpos
  have h7 : vertListOk n (List.range n) = true := by
    simp only [vertListOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      listSuffixCheck_eq_true_iff, Bool.not_eq_true', decide_eq_false_iff_not]
    refine ⟨⟨List.length_range, fun a ha => List.mem_range.mp ha⟩, fun j hj x hx => ?_⟩
    obtain ⟨l, hl, hleq⟩ := List.getElem_of_mem hx
    have hlt : j + 1 + l < n := by simp at hl; omega
    have hx' : x = j + 1 + l := by
      rw [← hleq, List.getElem_drop, List.getElem_range]
    have hj' : (List.range n)[j] = j := by simp
    omega
  have h8 : decide (0 < (walkSeq p).length) = true := by
    rw [walkSeq_length]; exact decide_eq_true (Nat.succ_pos _)
  have h9 : (!decide (k + 1 < (walkSeq p).length)) = true := by
    rw [walkSeq_length]; simp only [Bool.not_eq_true', decide_eq_false_iff_not]; omega
  have hedgeEq_of_graph : ∀ (E : List (ℕ × ℕ)) (T : SimpleGraph (Fin n)) [DecidableRel T.Adj],
      edgeInRange n E = true → Cslib.Complexity.Karp.edgeGraph n E = T →
      edgeSetEq E (graphEdges T) = true := by
    intro E T _ hr hEq
    simp only [edgeInRange, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', decide_eq_false_iff_not] at hr
    simp only [edgeSetEq, Bool.and_eq_true, List.all_eq_true]
    refine ⟨fun e he => ?_, fun e he => ?_⟩
    · have ⟨⟨h1, h2⟩, h3⟩ := hr e he
      have hadj : T.Adj ⟨e.1, h1⟩ ⟨e.2, h2⟩ := by
        rw [← hEq, edgeGraph_adj_iff]
        exact ⟨Fin.ne_of_val_ne h3, hasEdge_iff.mpr (Or.inl he)⟩
      rcases lt_or_gt_of_ne h3 with hlt | hgt
      · exact hasEdge_iff.mpr (Or.inl ((mem_graphEdges T).mpr ⟨h1, h2, hlt, hadj⟩))
      · exact hasEdge_iff.mpr (Or.inr ((mem_graphEdges T).mpr ⟨h2, h1, hgt, hadj.symm⟩))
    · obtain ⟨h1, h2, hlt, hadj⟩ := (mem_graphEdges T).mp he
      rw [← hEq, edgeGraph_adj_iff] at hadj
      exact hadj.2
  have h10 : edgeSetEq E₁ ((walkSeq p).headD []) = true := by
    rw [walkSeq_headD]
    exact hedgeEq_of_graph E₁ _ (Bool.and_eq_true _ _ |>.mp h4).1 rfl
  have h11 : edgeSetEq E₂ ((walkSeq p).getLastD []) = true := by
    rw [walkSeq_getLastD]
    exact hedgeEq_of_graph E₂ _ (Bool.and_eq_true _ _ |>.mp h5).1 rfl
  have h12 : (walkSeq p).all (isTriList n P (List.range n)) = true := by
    rw [List.all_eq_true]
    intro E hES
    obtain ⟨T, hT, rfl⟩ := walkSeq_all_tri hT₁ p E hES
    have ⟨hnc, hmx⟩ := (isTriangulation_iff hgp T).mp hT
    simp only [isTriList, Bool.and_eq_true]
    refine ⟨⟨graphEdges_inRange T, ?_⟩, ?_⟩
    · simp only [noCrossList, List.all_eq_true, Bool.not_eq_true']
      intro e₁ he₁ e₂ he₂
      obtain ⟨h1a, h1b, _, hadj1⟩ := (mem_graphEdges T).mp he₁
      obtain ⟨h2a, h2b, _, hadj2⟩ := (mem_graphEdges T).mp he₂
      cases hc : crossesInt (coordOf (P.getD e₁.1 ((0, 0), (0, 0))))
          (coordOf (P.getD e₁.2 ((0, 0), (0, 0))))
          (coordOf (P.getD e₂.1 ((0, 0), (0, 0))))
          (coordOf (P.getD e₂.2 ((0, 0), (0, 0)))) with
      | false => rfl
      | true =>
        exact (hnc _ _ _ _ hadj1 hadj2 ((crossesInt_iff_crosses
          ⟨e₁.1, h1a⟩ ⟨e₁.2, h1b⟩ ⟨e₂.1, h2a⟩ ⟨e₂.2, h2b⟩).mp hc)).elim
    · simp only [maxList, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]
      intro u hu v hv
      have hu' := List.mem_range.mp hu
      have hv' := List.mem_range.mp hv
      by_cases huv : u = v
      · exact Or.inl (Or.inl huv)
      · by_cases hadj : T.Adj ⟨u, hu'⟩ ⟨v, hv'⟩
        · left; right
          rcases lt_or_gt_of_ne huv with hlt | hgt
          · exact hasEdge_iff.mpr (Or.inl ((mem_graphEdges T).mpr ⟨hu', hv', hlt, hadj⟩))
          · exact hasEdge_iff.mpr (Or.inr ((mem_graphEdges T).mpr ⟨hv', hu', hgt, hadj.symm⟩))
        · right
          obtain ⟨x, y, hxy, hcr⟩ := hmx ⟨u, hu'⟩ ⟨v, hv'⟩ (Fin.ne_of_val_ne huv) hadj
          have hxyne : x ≠ y := T.ne_of_adj hxy
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hxyne) with hlt | hgt
          · exact ⟨(x.1, y.1), (mem_graphEdges T).mpr ⟨x.2, y.2, hlt, hxy⟩,
              (crossesInt_iff_crosses ⟨u, hu'⟩ ⟨v, hv'⟩ x y).mpr hcr⟩
          · exact ⟨(y.1, x.1), (mem_graphEdges T).mpr ⟨y.2, x.2, hgt, hxy.symm⟩,
              (crossesInt_iff_crosses ⟨u, hu'⟩ ⟨v, hv'⟩ y x).mpr hcr.swap_right⟩
  have h13 : stepsFlipOk (walkSeq p) = true := walkSeq_stepsFlipOk p
  simp only [check, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, Bool.and_true]

/-! ### Polynomial certificate size bound -/

private theorem edge_list_encode_length_le (E : List (ℕ × ℕ)) (n : ℕ)
    (hlen : E.length ≤ n * n) (h : ∀ e ∈ E, e.1 < n ∧ e.2 < n) :
    (bitEncode E).length ≤ n * n * (6 * n + 3) := by
  have hstep : ∀ L : List (ℕ × ℕ), (∀ e ∈ L, e.1 < n ∧ e.2 < n) →
      (bitEncode L).length ≤ L.length * (6 * n + 3) := by
    intro L hL
    induction L with
    | nil => exact Nat.zero_le _
    | cons e L ih =>
      have ⟨h1, h2⟩ := hL e (by simp)
      have hs1 : e.1.size ≤ n := Nat.size_le.mpr (h1.trans Nat.lt_two_pow_self)
      have hs2 : e.2.size ≤ n := Nat.size_le.mpr (h2.trans Nat.lt_two_pow_self)
      have htail := ih (fun x hx => hL x (by simp [hx]))
      change (delimit (delimit (bitEncode e.1) ++ bitEncode e.2) ++ bitEncode L).length ≤ _
      simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
        List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  exact (hstep E h).trans (Nat.mul_le_mul_right _ hlen)

open Classical in
private theorem length_certificate_le {x : List Bool}
    {i : FlipDistancePointSetTriangulationInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i)
    (p : (flipGraph i).Walk (T₁ i) (T₂ i)) (hplen : p.length ≤ i.1 * i.1) :
    (bitEncode ((List.range i.1, walkSeq p) : Certificate)).length ≤
      30 * (x.length + 1) ^ 5 := by
  obtain ⟨n, P, E₁, E₂, k⟩ := i
  dsimp only at hplen
  have hn_le : n ≤ x.length := by
    have hPlen : P.length = n := hw.1
    rw [← hPlen]
    exact decoded_middle_list_length_le hx
  have hU : (bitEncode (List.range n)).length ≤ n * (2 * n + 1) :=
    bounded_nat_list_encode_length_le (List.range n) n (by simp) (fun a ha => List.mem_range.mp ha)
  have hS_each : ∀ E ∈ walkSeq p, (bitEncode E).length ≤ n * n * (6 * n + 3) := by
    intro E hE
    obtain ⟨T, _, rfl⟩ := walkSeq_all_tri hw.2.2.2.2.2.1 p E hE
    exact edge_list_encode_length_le (graphEdges T) n (graphEdges_length_le T)
      fun e he => by
        obtain ⟨h1, h2, _, _⟩ := (mem_graphEdges T).mp he
        exact ⟨h1, h2⟩
  have hS_len_aux : ∀ L : List (List (ℕ × ℕ)),
      (∀ E ∈ L, (bitEncode E).length ≤ n * n * (6 * n + 3)) →
      (bitEncode L).length ≤ L.length * (2 * (n * n * (6 * n + 3)) + 1) := by
    intro L hL
    induction L with
    | nil => exact Nat.zero_le _
    | cons E L ih =>
      have h1 := hL E (by simp)
      have h2 := ih (fun F hF => hL F (by simp [hF]))
      change (delimit (bitEncode E) ++ bitEncode L).length ≤ _
      simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  have hS : (bitEncode (walkSeq p)).length ≤
      (n * n + 1) * (2 * (n * n * (6 * n + 3)) + 1) := by
    have h1 := hS_len_aux (walkSeq p) hS_each
    have hlen : (walkSeq p).length ≤ n * n + 1 := by rw [walkSeq_length]; omega
    exact h1.trans (Nat.mul_le_mul_right _ hlen)
  change (delimit (bitEncode (List.range n)) ++ bitEncode (walkSeq p)).length ≤ _
  simp only [List.length_append, length_delimit]
  have hm : n + 1 ≤ x.length + 1 := by omega
  have hpow : (n + 1) ^ 5 ≤ (x.length + 1) ^ 5 := Nat.pow_le_pow_left hm 5
  have hbound : 2 * (n * (2 * n + 1)) + 1 +
      (n * n + 1) * (2 * (n * n * (6 * n + 3)) + 1) ≤ 30 * (n + 1) ^ 5 := by
    have hexp : 30 * (n + 1) ^ 5 =
        30 * n ^ 5 + 150 * n ^ 4 + 300 * n ^ 3 + 300 * n ^ 2 + 150 * n + 30 := by ring
    have hlhs : 2 * (n * (2 * n + 1)) + 1 +
        (n * n + 1) * (2 * (n * n * (6 * n + 3)) + 1) =
        12 * n ^ 5 + 6 * n ^ 4 + 12 * n ^ 3 + 11 * n ^ 2 + 2 * n + 2 := by ring
    omega
  omega

/-! ### Raw bit-string verifier -/

private def natEqRaw (a b : List Bool) : Bool := decide (decodeNat a = decodeNat b)
private def natLtRaw (a b : List Bool) : Bool := decide (decodeNat a < decodeNat b)

private def edgeEqRaw (e f : List Bool) : Bool :=
  (natEqRaw (firstFrame e) (firstFrame f) && natEqRaw (afterFrame e) (afterFrame f)) ||
  (natEqRaw (firstFrame e) (afterFrame f) && natEqRaw (afterFrame e) (firstFrame f))

private def hasEdgeRaw (E u v : List Bool) : Bool :=
  anyF (fun k e => edgeEqRaw e k) (delimit u ++ v) E

private def edgeInRangeRaw (N E : List Bool) : Bool :=
  allF (fun n e =>
    natLtRaw (firstFrame e) n && natLtRaw (afterFrame e) n &&
      !natEqRaw (firstFrame e) (afterFrame e)) N E

private def edgeListWFRaw (N E : List Bool) : Bool :=
  edgeInRangeRaw N E &&
  allSuffixes (fun _ e rest => !hasEdgeRaw rest (firstFrame e) (afterFrame e)) [] E

private def edgeSetEqRaw (E E' : List Bool) : Bool :=
  allF (fun b e => hasEdgeRaw b (firstFrame e) (afterFrame e)) E' E &&
  allF (fun a e => hasEdgeRaw a (firstFrame e) (afterFrame e)) E E'

private def noCrossInnerRaw (c e₂ : List Bool) : Bool :=
  let P := firstFrame c
  let e₁ := afterFrame c
  !crossesRaw (frameAt (firstFrame e₁) P) (frameAt (afterFrame e₁) P)
    (frameAt (firstFrame e₂) P) (frameAt (afterFrame e₂) P)

private def noCrossRaw (P E : List Bool) : Bool :=
  allF (fun c e₁ => allF noCrossInnerRaw (delimit (firstFrame c) ++ e₁) (afterFrame c))
    (delimit P ++ E) E

private def maxCheckEdgeRaw (c e : List Bool) : Bool :=
  let P := firstFrame c
  let uv := afterFrame c
  crossesRaw (frameAt (firstFrame uv) P) (frameAt (afterFrame uv) P)
    (frameAt (firstFrame e) P) (frameAt (afterFrame e) P)

private def maxInnerRaw (c v : List Bool) : Bool :=
  let P := firstFrame c
  let Eu := afterFrame c
  let E := firstFrame Eu
  let u := afterFrame Eu
  natEqRaw u v || hasEdgeRaw E u v ||
    anyF maxCheckEdgeRaw (delimit P ++ (delimit u ++ v)) E

private def maxRaw (P U E : List Bool) : Bool :=
  allF (fun c u =>
    let P' := firstFrame c
    let UE := afterFrame c
    let U' := firstFrame UE
    let E' := afterFrame UE
    allF maxInnerRaw (delimit P' ++ (delimit E' ++ u)) U')
    (delimit P ++ (delimit U ++ E)) U

private def isTriRaw (c E : List Bool) : Bool :=
  let N := firstFrame c
  let PU := afterFrame c
  let P := firstFrame PU
  let U := afterFrame PU
  edgeInRangeRaw N E && noCrossRaw P E && maxRaw P U E

private def isFlipInnerRaw (c f : List Bool) : Bool :=
  let E := firstFrame c
  let E'e := afterFrame c
  let E' := firstFrame E'e
  let e := afterFrame E'e
  !edgeEqRaw e f &&
  !hasEdgeRaw E' (firstFrame e) (afterFrame e) &&
  allF (fun k x => edgeEqRaw x (firstFrame k) ||
    hasEdgeRaw (afterFrame k) (firstFrame x) (afterFrame x)) (delimit e ++ E') E &&
  allF (fun k y => edgeEqRaw y (firstFrame k) ||
    hasEdgeRaw (afterFrame k) (firstFrame y) (afterFrame y)) (delimit f ++ E) E'

private def isFlipRaw (E E' : List Bool) : Bool :=
  anyF (fun c e => anyF isFlipInnerRaw (delimit (firstFrame c) ++ (delimit (afterFrame c) ++ e))
    (afterFrame c)) (delimit E ++ E') E

private def ptsDistinctRaw (P : List Bool) : Bool :=
  allSuffixes (fun _ a rest => allF (fun p q => !coordEqRaw p q) a rest) [] P

private def ptsNoCol3Raw (ab c : List Bool) : Bool :=
  !orientZeroRaw (firstFrame ab) (afterFrame ab) c

private def ptsNoCol2Raw (a b r₂ : List Bool) : Bool :=
  allF ptsNoCol3Raw (delimit a ++ b) r₂

private def ptsNoCol1Raw (_ a r₁ : List Bool) : Bool :=
  allSuffixes ptsNoCol2Raw a r₁

private def ptsNoCollinearRaw (P : List Bool) : Bool :=
  allSuffixes ptsNoCol1Raw [] P

private def vertListOkRaw (N U : List Bool) : Bool :=
  frameCountEq N U &&
  allF (fun n a => natLtRaw a n) N U &&
  allSuffixes (fun _ a rest => allF (fun x y => !natEqRaw x y) a rest) [] U

private def stepsFlipOkRaw (S : List Bool) : Bool :=
  allSuffixes (fun _ E rest => !frameLt [] rest || isFlipRaw E (firstFrame rest)) [] S

private def checkRaw (x w : List Bool) : Bool :=
  let N := firstFrame x
  let x₁ := afterFrame x
  let P := firstFrame x₁
  let x₂ := afterFrame x₁
  let E₁ := firstFrame x₂
  let x₃ := afterFrame x₂
  let E₂ := firstFrame x₃
  let K := afterFrame x₃
  let U := firstFrame w
  let S := afterFrame w
  frameCountEq N P &&
  ptsDistinctRaw P &&
  ptsNoCollinearRaw P &&
  edgeListWFRaw N E₁ &&
  edgeListWFRaw N E₂ &&
  natLtRaw [] K &&
  vertListOkRaw N U &&
  frameLt [] S &&
  !frameLt (addRaw K [true]) S &&
  edgeSetEqRaw E₁ (firstFrame S) &&
  edgeSetEqRaw E₂ (lastFrame S) &&
  allF isTriRaw (delimit N ++ (delimit P ++ U)) S &&
  stepsFlipOkRaw S

private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := FlipDistancePointSetTriangulationInstance) q.1).isSome &&
  (bitDecode (α := Certificate) q.2).isSome &&
  checkRaw q.1 q.2

/-! ### Correctness of raw bit-string checks -/

private theorem edgeEqRaw_eq {p q : List Bool} {e f : ℕ × ℕ}
    (hp : bitDecode p = some e) (hq : bitDecode q = some f) :
    edgeEqRaw p q = edgeEq e f := by
  obtain ⟨hp1, hp2⟩ := decode_pair_fields hp
  obtain ⟨hq1, hq2⟩ := decode_pair_fields hq
  simp [edgeEqRaw, edgeEq, natEqRaw, Option.some.inj hp1, Option.some.inj hp2,
    Option.some.inj hq1, Option.some.inj hq2]

private theorem hasEdgeRaw_eq {Er u v : List Bool} {E : List (ℕ × ℕ)}
    (hE : bitDecode Er = some E) :
    hasEdgeRaw Er u v = hasEdge E (decodeNat u) (decodeNat v) := by
  rw [hasEdgeRaw, hasEdge, anyF_decode hE]
  intro q e hq
  obtain ⟨hq1, hq2⟩ := decode_pair_fields hq
  simp [edgeEqRaw, edgeEq, natEqRaw, firstFrame_delimit, afterFrame_delimit,
    Option.some.inj hq1, Option.some.inj hq2]

private theorem edgeInRangeRaw_eq {N Er : List Bool} {E : List (ℕ × ℕ)}
    (hE : bitDecode Er = some E) :
    edgeInRangeRaw N Er = edgeInRange (decodeNat N) E := by
  rw [edgeInRangeRaw, edgeInRange, allF_decode hE]
  intro q e hq
  obtain ⟨hq1, hq2⟩ := decode_pair_fields hq
  simp [natLtRaw, natEqRaw, Option.some.inj hq1, Option.some.inj hq2]

private theorem edgeListWFRaw_eq {N Er : List Bool} {E : List (ℕ × ℕ)}
    (hE : bitDecode Er = some E) :
    edgeListWFRaw N Er = edgeListWF (decodeNat N) E := by
  rw [edgeListWFRaw, edgeListWF, edgeInRangeRaw_eq hE]
  congr 1
  rw [allSuffixes_decode hE]
  intro b r e rs hb hr
  obtain ⟨hb1, hb2⟩ := decode_pair_fields hb
  rw [hasEdgeRaw_eq hr, Option.some.inj hb1, Option.some.inj hb2]

private theorem edgeSetEqRaw_eq {Er Er' : List Bool} {E E' : List (ℕ × ℕ)}
    (hE : bitDecode Er = some E) (hE' : bitDecode Er' = some E') :
    edgeSetEqRaw Er Er' = edgeSetEq E E' := by
  rw [edgeSetEqRaw, edgeSetEq]
  congr 1
  · rw [allF_decode hE]
    intro q e hq
    obtain ⟨hq1, hq2⟩ := decode_pair_fields hq
    rw [hasEdgeRaw_eq hE', Option.some.inj hq1, Option.some.inj hq2]
  · rw [allF_decode hE']
    intro q e hq
    obtain ⟨hq1, hq2⟩ := decode_pair_fields hq
    rw [hasEdgeRaw_eq hE, Option.some.inj hq1, Option.some.inj hq2]

-- Member-aware `allF_decode` and `anyF_decode`.
private theorem allF_decode_mem {α : Type} [BitstringEncoding α]
    {P : List Bool → List Bool → Bool} {Q : α → Bool} {c x : List Bool} {as : List α}
    (h : bitDecode (α := List α) x = some as)
    (hPQ : ∀ b a, a ∈ as → bitDecode (α := α) b = some a → P c b = Q a) :
    allF P c x = as.all Q := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  simp only [allF, hb]
  clear h hb hm
  induction hf with
  | nil => rfl
  | cons hba _ ih =>
    simp [hPQ _ _ (by simp) hba, ih fun b a ha => hPQ b a (by simp [ha])]

private theorem anyF_decode_mem {α : Type} [BitstringEncoding α]
    {P : List Bool → List Bool → Bool} {Q : α → Bool} {c x : List Bool} {as : List α}
    (h : bitDecode (α := List α) x = some as)
    (hPQ : ∀ b a, a ∈ as → bitDecode (α := α) b = some a → P c b = Q a) :
    anyF P c x = as.any Q := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  simp only [anyF, hb]
  clear h hb hm
  induction hf with
  | nil => rfl
  | cons hba _ ih =>
    simp [hPQ _ _ (by simp) hba, ih fun b a ha => hPQ b a (by simp [ha])]

private theorem noCrossRaw_eq' {Pr Er : List Bool} {P : List ((ℕ × ℕ) × (ℕ × ℕ))}
    {E : List (ℕ × ℕ)} (hP : bitDecode Pr = some P) (hE : bitDecode Er = some E)
    (hr : edgeInRange P.length E = true) :
    noCrossRaw Pr Er = noCrossList P E := by
  simp only [edgeInRange, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hr
  rw [noCrossRaw, noCrossList, allF_decode_mem hE]
  intro q₁ e₁ h1 hq₁
  simp only [firstFrame_delimit, afterFrame_delimit]
  obtain ⟨hq1a, hq1b⟩ := decode_pair_fields hq₁
  have ⟨⟨h1a, h1b⟩, _⟩ := hr e₁ h1
  have ha1 : decodeNat (firstFrame q₁) < P.length := by rwa [Option.some.inj hq1a]
  have hb1 : decodeNat (afterFrame q₁) < P.length := by rwa [Option.some.inj hq1b]
  rw [allF_decode_mem hE]
  intro q₂ e₂ h2 hq₂
  obtain ⟨hq2a, hq2b⟩ := decode_pair_fields hq₂
  have ⟨⟨h2a, h2b⟩, _⟩ := hr e₂ h2
  have ha2 : decodeNat (firstFrame q₂) < P.length := by rwa [Option.some.inj hq2a]
  have hb2 : decodeNat (afterFrame q₂) < P.length := by rwa [Option.some.inj hq2b]
  simp only [noCrossInnerRaw, firstFrame_delimit, afterFrame_delimit]
  rw [crossesRaw_eq (frameAt_decode hP ha1) (frameAt_decode hP hb1)
    (frameAt_decode hP ha2) (frameAt_decode hP hb2)]
  simp only [Option.some.inj hq1a, Option.some.inj hq1b,
    Option.some.inj hq2a, Option.some.inj hq2b, List.getD_eq_getElem _ _ h1a,
    List.getD_eq_getElem _ _ h1b, List.getD_eq_getElem _ _ h2a, List.getD_eq_getElem _ _ h2b]

private theorem maxRaw_eq {Pr Ur Er : List Bool} {P : List ((ℕ × ℕ) × (ℕ × ℕ))}
    {U : List ℕ} {E : List (ℕ × ℕ)} (hP : bitDecode Pr = some P) (hU : bitDecode Ur = some U)
    (hE : bitDecode Er = some E) (hUlt : ∀ u ∈ U, u < P.length)
    (hr : edgeInRange P.length E = true) :
    maxRaw Pr Ur Er = maxList P U E := by
  simp only [edgeInRange, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hr
  rw [maxRaw, maxList, allF_decode_mem hU]
  intro qu u hu hqu
  simp only [firstFrame_delimit, afterFrame_delimit]
  have hu' : decodeNat qu < P.length := by rw [Option.some.inj hqu]; exact hUlt u hu
  rw [allF_decode_mem hU]
  intro qv v hv hqv
  have hv' : decodeNat qv < P.length := by rw [Option.some.inj hqv]; exact hUlt v hv
  simp only [maxInnerRaw, firstFrame_delimit, afterFrame_delimit, natEqRaw,
    hasEdgeRaw_eq hE, Option.some.inj hqu, Option.some.inj hqv]
  congr 1
  rw [anyF_decode_mem hE]
  intro qe e he hqe
  obtain ⟨hqea, hqeb⟩ := decode_pair_fields hqe
  have ⟨⟨hea, heb⟩, _⟩ := hr e he
  have hae : decodeNat (firstFrame qe) < P.length := by rwa [Option.some.inj hqea]
  have hbe : decodeNat (afterFrame qe) < P.length := by rwa [Option.some.inj hqeb]
  simp only [maxCheckEdgeRaw, firstFrame_delimit, afterFrame_delimit]
  rw [crossesRaw_eq (frameAt_decode hP hu') (frameAt_decode hP hv')
    (frameAt_decode hP hae) (frameAt_decode hP hbe)]
  simp only [Option.some.inj hqu, Option.some.inj hqv, Option.some.inj hqea, Option.some.inj hqeb,
    List.getD_eq_getElem _ _ (hUlt u hu), List.getD_eq_getElem _ _ (hUlt v hv),
    List.getD_eq_getElem _ _ hea, List.getD_eq_getElem _ _ heb]

private theorem isFlipRaw_eq {Er Er' : List Bool} {E E' : List (ℕ × ℕ)}
    (hE : bitDecode Er = some E) (hE' : bitDecode Er' = some E') :
    isFlipRaw Er Er' = isFlipList E E' := by
  rw [isFlipRaw, isFlipList, anyF_decode hE]
  intro qe e hqe
  simp only [firstFrame_delimit, afterFrame_delimit]
  rw [anyF_decode hE']
  intro qf f hqf
  obtain ⟨hqea, hqeb⟩ := decode_pair_fields hqe
  simp only [isFlipInnerRaw, firstFrame_delimit, afterFrame_delimit, edgeEqRaw_eq hqe hqf,
    hasEdgeRaw_eq hE', Option.some.inj hqea, Option.some.inj hqeb]
  congr 1
  · congr 1
    rw [allF_decode hE]
    intro qx x hqx
    obtain ⟨hqxa, hqxb⟩ := decode_pair_fields hqx
    simp [firstFrame_delimit, afterFrame_delimit, edgeEqRaw_eq hqx hqe, hasEdgeRaw_eq hE',
      Option.some.inj hqxa, Option.some.inj hqxb]
  · rw [allF_decode hE']
    intro qy y hqy
    obtain ⟨hqya, hqyb⟩ := decode_pair_fields hqy
    simp [firstFrame_delimit, afterFrame_delimit, edgeEqRaw_eq hqy hqf, hasEdgeRaw_eq hE,
      Option.some.inj hqya, Option.some.inj hqyb]

private theorem firstFrame_list_decode {α : Type} [BitstringEncoding α] {x : List Bool}
    {a : α} {as : List α} (h : bitDecode (α := List α) x = some (a :: as)) :
    bitDecode (α := α) (firstFrame x) = some a := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some (a :: as) at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  cases hf with
  | @cons b _ bs' _ hba _ =>
    rw [blocks_decode_sound hb]
    simpa [firstFrame_delimit] using hba

private theorem stepsFlipOkRaw_eq {Sr : List Bool} {S : List (List (ℕ × ℕ))}
    (hS : bitDecode Sr = some S) : stepsFlipOkRaw Sr = stepsFlipOk S := by
  rw [stepsFlipOkRaw, stepsFlipOk, allSuffixes_decode hS]
  intro b r E rs hb hr
  rw [frameLt_decode hr]
  cases rs with
  | nil => simp
  | cons E' rs' =>
    have hhd : bitDecode (firstFrame r) = some E' := firstFrame_list_decode hr
    have h0 : decodeNat [] = 0 := rfl
    simp [h0, isFlipRaw_eq hb hhd]

private theorem checkRaw_eq {x w : List Bool}
    {i : FlipDistancePointSetTriangulationInstance} {W : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some W) :
    checkRaw x w = check i W := by
  obtain ⟨n, P, E₁, E₂, k⟩ := i
  obtain ⟨U, S⟩ := W
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hP, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hE₁, hx₃⟩ := decode_pair_fields hx₂
  obtain ⟨hE₂, hK⟩ := decode_pair_fields hx₃
  obtain ⟨hU, hS⟩ := decode_pair_fields hw
  have en : decodeNat (firstFrame x) = n := Option.some.inj hN
  have ek : decodeNat (afterFrame (afterFrame (afterFrame (afterFrame x)))) = k :=
    Option.some.inj hK
  have h1 : frameCountEq (firstFrame x) (firstFrame (afterFrame x)) = decide (P.length = n) := by
    rw [frameCountEq_decode hP, en]
  have h2 : ptsDistinctRaw (firstFrame (afterFrame x)) = ptsDistinct P := by
    rw [ptsDistinctRaw, ptsDistinct, allSuffixes_decode hP]
    intro b r a rs hb hr
    rw [allF_decode hr]
    intro q c hq
    rw [coordEqRaw_eq hb hq]
  have h3 : ptsNoCollinearRaw (firstFrame (afterFrame x)) = ptsNoCollinear P := by
    rw [ptsNoCollinearRaw, ptsNoCollinear, allSuffixes_decode hP]
    intro b₁ r₁ a rs₁ hb₁ hr₁
    rw [ptsNoCol1Raw, allSuffixes_decode hr₁]
    intro b₂ r₂ b rs₂ hb₂ hr₂
    rw [ptsNoCol2Raw, allF_decode hr₂]
    intro b₃ c hb₃
    simp only [ptsNoCol3Raw, firstFrame_delimit, afterFrame_delimit, orientZeroRaw_eq hb₁ hb₂ hb₃]
  have h4 : edgeListWFRaw (firstFrame x) (firstFrame (afterFrame (afterFrame x))) =
      edgeListWF n E₁ := by rw [edgeListWFRaw_eq hE₁, en]
  have h5 : edgeListWFRaw (firstFrame x) (firstFrame (afterFrame (afterFrame (afterFrame x)))) =
      edgeListWF n E₂ := by rw [edgeListWFRaw_eq hE₂, en]
  have h6 : natLtRaw [] (afterFrame (afterFrame (afterFrame (afterFrame x)))) = decide (0 < k) := by
    rw [natLtRaw, ek]; rfl
  have h7 : vertListOkRaw (firstFrame x) (firstFrame w) = vertListOk n U := by
    rw [vertListOkRaw, vertListOk, frameCountEq_decode hU, en]
    congr 1
    · congr 1
      rw [allF_decode hU]
      intro q a hq
      rw [natLtRaw, Option.some.inj hq, en]
    · rw [allSuffixes_decode hU]
      intro b r a rs hb hr
      rw [allF_decode hr]
      intro q c hq
      rw [natEqRaw, Option.some.inj hb, Option.some.inj hq]
  have h8 : frameLt [] (afterFrame w) = decide (0 < S.length) := by
    rw [frameLt_decode hS]; rfl
  have h9 : (!frameLt (addRaw (afterFrame (afterFrame (afterFrame (afterFrame x)))) [true])
      (afterFrame w)) = !decide (k + 1 < S.length) := by
    rw [frameLt_decode hS, decodeNat_addRaw, ek]; rfl
  have h13 : stepsFlipOkRaw (afterFrame w) = stepsFlipOk S := stepsFlipOkRaw_eq hS
  -- Combine prefix checks so `P.length = n`, `0 < S.length`, and `U.all (· < n)` are in scope for
  -- `head`, `last`, and `isTriRaw`.
  dsimp only [checkRaw, check]
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h13]
  by_cases hPlen : P.length = n
  · by_cases hSpos : 0 < S.length
    · by_cases hUok : vertListOk n U = true
      · cases hSc : S with
        | nil => simp [hSc] at hSpos
        | cons E₀ S' =>
          subst hSc
          have hS0 : bitDecode (firstFrame (afterFrame w)) = some E₀ :=
            firstFrame_list_decode hS
          have hSlast_dec : bitDecode (lastFrame (afterFrame w)) =
              some ((E₀ :: S').getLast (List.cons_ne_nil _ _)) :=
            lastFrame_decode hS (List.cons_ne_nil _ _)
          have h10 : edgeSetEqRaw (firstFrame (afterFrame (afterFrame x)))
              (firstFrame (afterFrame w)) = edgeSetEq E₁ ((E₀ :: S').headD []) := by
            simpa using edgeSetEqRaw_eq hE₁ hS0
          have h11 : edgeSetEqRaw (firstFrame (afterFrame (afterFrame (afterFrame x))))
              (lastFrame (afterFrame w)) = edgeSetEq E₂ ((E₀ :: S').getLastD []) := by
            have hl : ∀ (a : List (ℕ × ℕ)) (as : List (List (ℕ × ℕ))),
                (a :: as).getLastD [] = (a :: as).getLast (List.cons_ne_nil _ _) := by
              intro a as
              induction as generalizing a with
              | nil => rfl
              | cons y ys ih => simpa using ih y
            rw [hl E₀ S']
            exact edgeSetEqRaw_eq hE₂ hSlast_dec
          have hUlt : ∀ u ∈ U, u < P.length := by
            simp only [vertListOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hUok
            intro u hu; rw [hPlen]; exact hUok.1.2 u hu
          have h12 : allF isTriRaw
              (delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ firstFrame w))
              (afterFrame w) = (E₀ :: S').all (isTriList n P U) := by
            rw [allF_decode hS]
            intro qE E hqE
            simp only [isTriRaw, isTriList, firstFrame_delimit, afterFrame_delimit,
              edgeInRangeRaw_eq hqE, en]
            cases hrg : edgeInRange n E with
            | false => simp
            | true =>
              have hrg' : edgeInRange P.length E = true := hPlen.symm ▸ hrg
              simp [noCrossRaw_eq' hP hqE hrg', maxRaw_eq hP hU hqE hUlt hrg']
          rw [h10, h11, h12]
      · simp [hUok]
    · simp [hSpos]
  · simp [hPlen]

private theorem verify_of_decode {x w : List Bool}
    {i : FlipDistancePointSetTriangulationInstance} {W : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some W) :
    verify (x, w) = check i W := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := FlipDistancePointSetTriangulationInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) :
    verify (x, w) = false := by
  simp [verify, hw]

/-! ### Polynomial-time bound for `verify` -/

private theorem polyEdgeEq {f g : List Bool → List Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => edgeEqRaw (f s) (g s) :=
  combine Bool.or
    (combine Bool.and (polyNatEq (hf.comp polyFirstFrame) (hg.comp polyFirstFrame))
      (polyNatEq (hf.comp polyAfterFrame) (hg.comp polyAfterFrame)))
    (combine Bool.and (polyNatEq (hf.comp polyFirstFrame) (hg.comp polyAfterFrame))
      (polyNatEq (hf.comp polyAfterFrame) (hg.comp polyFirstFrame)))

private theorem polyHasEdge {e u v : List Bool → List Bool} (he : IsPolyTime e)
    (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime fun s => hasEdgeRaw (e s) (u s) (v s) :=
  polyAnyF (P := fun k e => edgeEqRaw e k) (polyEdgeEq polyAfterFrame polyFirstFrame)
    (polyPack hu hv) he

private theorem polyEdgeInRange {n e : List Bool → List Bool} (hn : IsPolyTime n)
    (he : IsPolyTime e) : IsPolyTime fun s => edgeInRangeRaw (n s) (e s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hP : IsPolyTime fun s =>
      natLtRaw (firstFrame (afterFrame s)) (firstFrame s) &&
        natLtRaw (afterFrame (afterFrame s)) (firstFrame s) &&
        !natEqRaw (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    combine Bool.and
      (combine Bool.and (polyNatLt (hA.comp hF) hF) (polyNatLt (hA.comp hA) hF))
      (polyNotB (polyNatEq (hA.comp hF) (hA.comp hA)))
  exact polyAllF hP hn he

private theorem polyEdgeSetEq {a b : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun s => edgeSetEqRaw (a s) (b s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hP : IsPolyTime fun s => hasEdgeRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyHasEdge hF (hA.comp hF) (hA.comp hA)
  exact combine Bool.and (polyAllF hP hb ha) (polyAllF hP ha hb)

private theorem polyIsFlipRaw {a b : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun s => isFlipRaw (a s) (b s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hSub : IsPolyTime fun s =>
      edgeEqRaw (afterFrame s) (firstFrame (firstFrame s)) ||
        hasEdgeRaw (afterFrame (firstFrame s))
          (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    combine Bool.or (polyEdgeEq hA (hF.comp hF))
      (polyHasEdge (hF.comp hA) (hA.comp hF) (hA.comp hA))
  have hInner : IsPolyTime fun s => isFlipInnerRaw (firstFrame s) (afterFrame s) := by
    have hE := hF.comp hF
    have hE' := (hF.comp hA).comp hF
    have he := (hF.comp hA).comp hA
    have hf := hA
    exact combine Bool.and
      (combine Bool.and
        (combine Bool.and (polyNotB (polyEdgeEq he hf))
          (polyNotB (polyHasEdge hE' (he.comp hF) (he.comp hA))))
        (polyAllF hSub (polyPack he hE') hE))
      (polyAllF hSub (polyPack hf hE) hE')
  have hOuter : IsPolyTime fun s =>
      anyF isFlipInnerRaw
        (delimit (firstFrame (firstFrame s)) ++
          (delimit (afterFrame (firstFrame s)) ++ afterFrame s))
        (afterFrame (firstFrame s)) :=
    polyAnyF hInner (polyPack (hF.comp hF) (polyPack (hF.comp hA) hA)) (hF.comp hA)
  exact polyAnyF hOuter (polyPack ha hb) ha

private theorem polyPtsDistinct {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime fun s => ptsDistinctRaw (f s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hC0 : IsPolyTime (fun _ : List Bool => ([] : List Bool)) :=
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []
  have hIn : IsPolyTime fun s =>
      allF (fun p q => !coordEqRaw p q) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyAllF (polyNotB (polyCoordEq hF hA)) (hA.comp hF) (hA.comp hA)
  exact polyAllSuffixes hIn hC0 hf

private theorem polyPtsNoCol3 :
    IsPolyTime fun s => ptsNoCol3Raw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hFF : IsPolyTime fun s => firstFrame (firstFrame s) := hF.comp hF
  have hFA : IsPolyTime fun s => afterFrame (firstFrame s) := hF.comp hA
  exact polyNotB (polyOrientZero hFF hFA hA)

private theorem polyPtsNoCollinear {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime fun s => ptsNoCollinearRaw (f s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hC0 : IsPolyTime (fun _ : List Bool => ([] : List Bool)) :=
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []
  have hAF : IsPolyTime fun s => firstFrame (afterFrame s) := hA.comp hF
  have hAA : IsPolyTime fun s => afterFrame (afterFrame s) := hA.comp hA
  have hIn2 : IsPolyTime fun s =>
      ptsNoCol2Raw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyAllF polyPtsNoCol3 (polyPack hF hAF) hAA
  have hIn1 : IsPolyTime fun s =>
      ptsNoCol1Raw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyAllSuffixes hIn2 hAF hAA
  exact polyAllSuffixes hIn1 hC0 hf

private theorem polyEdgeListWF {fn fe : List Bool → List Bool} (hn : IsPolyTime fn)
    (he : IsPolyTime fe) : IsPolyTime fun s => edgeListWFRaw (fn s) (fe s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hC0 : IsPolyTime (fun _ : List Bool => ([] : List Bool)) :=
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []
  exact combine Bool.and (polyEdgeInRange hn he)
    (polyAllSuffixes (polyNotB (polyHasEdge (hA.comp hA) ((hA.comp hF).comp hF)
      ((hA.comp hF).comp hA))) hC0 he)

private theorem polyVertListOk {fn fu : List Bool → List Bool} (hn : IsPolyTime fn)
    (hu : IsPolyTime fu) : IsPolyTime fun s => vertListOkRaw (fn s) (fu s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hC0 : IsPolyTime (fun _ : List Bool => ([] : List Bool)) :=
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []
  exact combine Bool.and
    (combine Bool.and (polyFrameCountEq hn hu) (polyAllF (polyNatLt hA hF) hn hu))
    (polyAllSuffixes (polyAllF (polyNotB (polyNatEq hF hA)) (hA.comp hF) (hA.comp hA)) hC0 hu)

private theorem polyIsTriRaw : IsPolyTime fun s => isTriRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hFF : IsPolyTime fun s => firstFrame (firstFrame s) := hF.comp hF
  have hFA : IsPolyTime fun s => afterFrame (firstFrame s) := hF.comp hA
  have hFAF : IsPolyTime fun s => firstFrame (afterFrame (firstFrame s)) := hFA.comp hF
  have hFAA : IsPolyTime fun s => afterFrame (afterFrame (firstFrame s)) := hFA.comp hA
  have hAF : IsPolyTime fun s => firstFrame (afterFrame s) := hA.comp hF
  have hAA : IsPolyTime fun s => afterFrame (afterFrame s) := hA.comp hA
  have hp1 : IsPolyTime fun s =>
      frameAt (firstFrame (afterFrame (firstFrame s))) (firstFrame (firstFrame s)) :=
    polyFrameAt hFAF hFF
  have hp2 : IsPolyTime fun s =>
      frameAt (afterFrame (afterFrame (firstFrame s))) (firstFrame (firstFrame s)) :=
    polyFrameAt hFAA hFF
  have hp3 : IsPolyTime fun s => frameAt (firstFrame (afterFrame s)) (firstFrame (firstFrame s)) :=
    polyFrameAt hAF hFF
  have hp4 : IsPolyTime fun s => frameAt (afterFrame (afterFrame s)) (firstFrame (firstFrame s)) :=
    polyFrameAt hAA hFF
  have hNCIn : IsPolyTime fun s => noCrossInnerRaw (firstFrame s) (afterFrame s) := by
    have h0 := polyNotB (polyCrosses hp1 hp2 hp3 hp4)
    have heq : (fun s => !crossesRaw
        (frameAt (firstFrame (afterFrame (firstFrame s))) (firstFrame (firstFrame s)))
        (frameAt (afterFrame (afterFrame (firstFrame s))) (firstFrame (firstFrame s)))
        (frameAt (firstFrame (afterFrame s)) (firstFrame (firstFrame s)))
        (frameAt (afterFrame (afterFrame s)) (firstFrame (firstFrame s)))) =
        fun s => noCrossInnerRaw (firstFrame s) (afterFrame s) := by
      funext s; dsimp only [noCrossInnerRaw]
    exact heq ▸ h0
  have hNCOut : IsPolyTime fun s =>
      allF noCrossInnerRaw (delimit (firstFrame (firstFrame s)) ++ afterFrame s)
        (afterFrame (firstFrame s)) :=
    polyAllF hNCIn (polyPack hFF hA) hFA
  have hMaxEdge : IsPolyTime fun s => maxCheckEdgeRaw (firstFrame s) (afterFrame s) := by
    have h0 := polyCrosses hp1 hp2 hp3 hp4
    have heq : (fun s => crossesRaw
        (frameAt (firstFrame (afterFrame (firstFrame s))) (firstFrame (firstFrame s)))
        (frameAt (afterFrame (afterFrame (firstFrame s))) (firstFrame (firstFrame s)))
        (frameAt (firstFrame (afterFrame s)) (firstFrame (firstFrame s)))
        (frameAt (afterFrame (afterFrame s)) (firstFrame (firstFrame s)))) =
        fun s => maxCheckEdgeRaw (firstFrame s) (afterFrame s) := by
      funext s; dsimp only [maxCheckEdgeRaw]
    exact heq ▸ h0
  have hMaxIn : IsPolyTime fun s => maxInnerRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.or (polyNatEq hFAA hA) (polyHasEdge hFAF hFAA hA))
      (polyAnyF hMaxEdge (polyPack hFF (polyPack hFAA hA)) hFAF)
  have hMaxOut : IsPolyTime fun s =>
      allF maxInnerRaw
        (delimit (firstFrame (firstFrame s)) ++
          (delimit (afterFrame (afterFrame (firstFrame s))) ++ afterFrame s))
        (firstFrame (afterFrame (firstFrame s))) :=
    polyAllF hMaxIn (polyPack hFF (polyPack hFAA hA)) hFAF
  exact combine Bool.and
    (combine Bool.and (polyEdgeInRange hFF hA) (polyAllF hNCOut (polyPack hFAF hA) hA))
    (polyAllF hMaxOut (polyPack hFAF (polyPack hFAA hA)) hFAA)

private theorem polyStepsFlipOk {fs : List Bool → List Bool} (hs : IsPolyTime fs) :
    IsPolyTime fun s => stepsFlipOkRaw (fs s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hC0 : IsPolyTime (fun _ : List Bool => ([] : List Bool)) :=
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []
  exact polyAllSuffixes
    (combine Bool.or (polyNotB (polyFrameLt hC0 (hA.comp hA)))
      (polyIsFlipRaw (hA.comp hF) ((hA.comp hA).comp hF)))
    hC0 hs

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hN : IsPolyTime fun s => firstFrame (X s) := hX.comp hF
  have hP : IsPolyTime fun s => firstFrame (afterFrame (X s)) := (hX.comp hA).comp hF
  have hE₁ : IsPolyTime fun s => firstFrame (afterFrame (afterFrame (X s))) :=
    ((hX.comp hA).comp hA).comp hF
  have hE₂ : IsPolyTime fun s => firstFrame (afterFrame (afterFrame (afterFrame (X s)))) :=
    (((hX.comp hA).comp hA).comp hA).comp hF
  have hK : IsPolyTime fun s => afterFrame (afterFrame (afterFrame (afterFrame (X s)))) :=
    (((hX.comp hA).comp hA).comp hA).comp hA
  have hU : IsPolyTime fun s => firstFrame (W s) := hW.comp hF
  have hS : IsPolyTime fun s => afterFrame (W s) := hW.comp hA
  have hC0 : IsPolyTime (fun _ : List Bool => ([] : List Bool)) :=
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []
  have hC1 : IsPolyTime (fun _ : List Bool => ([true] : List Bool)) :=
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [true]
  have h1 := polyFrameCountEq hN hP
  have h2 := polyPtsDistinct hP
  have h3 := polyPtsNoCollinear hP
  have h4 := polyEdgeListWF hN hE₁
  have h5 := polyEdgeListWF hN hE₂
  have h6 := polyNatLt hC0 hK
  have h7 := polyVertListOk hN hU
  have h8 := polyFrameLt hC0 hS
  have h9 := polyNotB (polyFrameLt (polyAdd hK hC1) hS)
  have h10 := polyEdgeSetEq hE₁ (hS.comp hF)
  have h11 := polyEdgeSetEq hE₂ (hS.comp polyLastFrame)
  have h12 := polyAllF polyIsTriRaw (polyPack hN (polyPack hP hU)) hS
  have h13 := polyStepsFlipOk hS
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      h1 h2) h3) h4) h5) h6) h7) h8) h9) h10) h11) h12) h13

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hPt : PolyDecodable ((ℕ × ℕ) × (ℕ × ℕ)) :=
    polyDecodable_prod (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hEdgeList : PolyDecodable (List (ℕ × ℕ)) :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hinst : PolyDecodable FlipDistancePointSetTriangulationInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list hPt)
        (polyDecodable_prod hEdgeList (polyDecodable_prod hEdgeList polyDecodable_nat)))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat) (polyDecodable_list hEdgeList)
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-! ### Membership in NP -/

/-- **FLIP DISTANCE OF POINT-SET TRIANGULATIONS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem flipDistancePointSetTriangulation_mem_NP :
    flipDistancePointSetTriangulationDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 30 * (Polynomial.X + 1) ^ 5, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := FlipDistancePointSetTriangulationInstance) x with
  | none =>
    simp [flipDistancePointSetTriangulationDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [flipDistancePointSetTriangulationDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, p₀, hp₀⟩
      have hshort : ∃ p : (flipGraph i).Walk (T₁ i) (T₂ i),
          p.length ≤ i.2.2.2.2 ∧ p.length ≤ i.1 * i.1 := by
        by_cases hk : i.2.2.2.2 ≤ i.1 * i.1
        · exact ⟨p₀, hp₀, hp₀.trans hk⟩
        · obtain ⟨p₁, hp₁⟩ := exists_walk_le_sq hw
          exact ⟨p₁, by omega, hp₁⟩
      obtain ⟨p, hpk, hp2⟩ := hshort
      refine ⟨bitEncode ((List.range i.1, walkSeq p) : Certificate), ?_, ?_⟩
      · simpa using length_certificate_le hx hw p hp2
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hw p hpk
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some W =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation
