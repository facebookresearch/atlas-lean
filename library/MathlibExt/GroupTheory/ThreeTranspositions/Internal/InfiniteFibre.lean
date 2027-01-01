/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.ThreeTranspositions.Internal.ReducedModules
import Mathlib.Algebra.Group.Commute.Hom
import Mathlib.Algebra.Group.End
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Data.Set.Finite.Lattice

/-!
# A criterion for finiteness of a commuting profile

If almost every pair in one fibre is exchanged by a point centralizing the
reference set, two independent families of exchanges detect whether a point
can belong to that fibre up to conjugation. This allows induction on orbits
of profiles, without identifying every ambient point.
-/

namespace MathlibExt.GroupTheory.ThreeTranspositions.Internal

namespace Fibre

variable {G : Type} [Group G] {D H A : Set G} {x y z u v t a b : G}

open Subgroup

private def R (g x : G) := g * x * g⁻¹

private def good (H : Set G) (x y : G) := ¬ Commute x y ∧ R x y ∈ centralizer H

private def bad (H A : Set G) (x : G) := {y | y ∈ A ∧ ¬ good H x y}

private def small (A : Set G) (x t : G) := {u | u ∈ A ∧ ¬ Commute (R x u) t}.Finite

/- Two points have the same commuting profile on the reference set. -/
@[expose] public def same (H : Set G) (x y : G) := ∀ h ∈ H, Commute h x ↔ Commute h y

/- The profile fibre of `x` in the ambient set `D`. -/
@[expose] public def slice (D H : Set G) (x : G) := {t | t ∈ D ∧ same H x t}

/- A point has finite profile fibre, or can be carried into `A` by the group
of the reference set. -/
@[expose] public def controlled (D H A : Set G) (x : G) :=
  (slice D H x).Finite ∨ ∃ g ∈ closure H, g * x * g⁻¹ ∈ A

private lemma shift (g x y : G) : Commute (R g x) (R g y) ↔ Commute x y := by
  change Commute (MulAut.conj g x) (MulAut.conj g y) ↔ _
  simp only [Commute, SemiconjBy, ← map_mul, EmbeddingLike.apply_eq_iff_eq]

private lemma fixed {g x : G} (c : Commute g x) : R g x = x := by
  rw [R, c.eq, mul_inv_cancel_right]

private lemma inj (g : G) : Function.Injective (R g) := (MulAut.conj g).injective

private lemma distribute (g x y : G) : R g (R x y) = R (R g x) (R g y) := by
  simp [R, mul_assoc]

private lemma away {g : G} (c : Commute g x) : Commute (R g y) x ↔ Commute y x := by
  have eq := shift g y x
  rwa [fixed c] at eq

private lemma toward {g : G} (c : Commute g x) : Commute x (R g y) ↔ Commute x y := by
  have eq := shift g x y
  rwa [fixed c] at eq

private lemma holds (c : x ∈ centralizer H) (ht : t ∈ H) : Commute x t :=
  (show Commute t x from mem_centralizer_iff.mp c _ ht).symm

private lemma preserve (c : x ∈ centralizer H) (t : G) : same H t (R x t) :=
  fun _ h => (toward (holds c h)).symm

private lemma change (a : small A x u) (b : small A x v) : small A x (R u v) := by
  apply ((show Set.Finite _ from a).union b).subset
  rintro i ⟨hi, n⟩
  by_cases h : Commute (R x i) u
  · exact Or.inr ⟨hi, fun e => n ((h.mul_right e).mul_right h.inv_right)⟩
  exact Or.inl ⟨hi, h⟩

private structure Block (D H A : Set G) : Prop where
  space : Reduced G D
  sub : A ⊆ D
  base : H ⊆ D
  many : A.Infinite
  moves : ∀ x ∈ A, x ∉ centralizer H
  sparse : ∀ x ∈ A, (bad H A x).Finite

namespace Block

variable (s : Block D H A)
include s

private lemma mem (g : G) (hx : x ∈ D) : R g x ∈ D := s.space.stable _ _ hx

private lemma swap (hx : x ∈ D) (hy : y ∈ D) (n : ¬ Commute x y) : R x y = R y x :=
  s.space.cross _ hx _ hy n

private lemma twice (hx : x ∈ D) (y : G) : R x (R x y) = y := by
  change MulAut.conj x (MulAut.conj x y) = y
  rw [← MulAut.mul_apply, ← map_mul, ← pow_two, s.space.sq _ hx, map_one]
  rfl

private lemma sym (hx : x ∈ A) (hy : y ∈ A) (p : good H x y) : good H y x := by
  refine ⟨fun c => p.1 c.symm, ?_⟩
  rw [← s.swap (s.sub hx) (s.sub hy) p.1]; exact p.2

private lemma swapped (hx : x ∈ A) (hy : y ∈ A) (p : good H x y) : R (R x y) x = y := by
  have n : ¬ Commute x (R x y) := mt (toward (Commute.refl x)).mp p.1
  rw [← s.swap (s.sub hx) (s.mem x (s.sub hy)) n, s.twice (s.sub hx)]

private lemma outside (hx : x ∈ A) (hy : y ∈ A) (ht : t ∈ A)
    (xy : good H x y) (xt : good H x t) (yt : good H y t) : Commute (R x y) t := by
  by_contra n
  have p : R t (R x y) ∈ centralizer H := by
    rw [distribute, R]
    have a := (s.sym hx ht xt).2
    have b := (s.sym hy ht yt).2
    exact (centralizer H).mul_mem ((centralizer H).mul_mem a b) ((centralizer H).inv_mem a)
  rw [← s.swap (s.mem x (s.sub hy)) (s.sub ht) n] at p
  apply s.moves _ ht
  apply mem_centralizer_iff.mpr
  intro h hh
  exact ((away (holds xy.2 hh)).mp (holds p hh)).symm.eq

private lemma other (hx : x ∈ A) (hy : y ∈ A) (xy : good H x y) : small A x y := by
  apply ((s.sparse x hx).union (s.sparse y hy)).subset
  rintro u ⟨hu, n⟩
  by_cases p : good H x u
  · exact Or.inr ⟨hu, fun m => n (s.outside hx hu hy p xy (s.sym hy hu m))⟩
  exact Or.inl ⟨hu, p⟩

private lemma self (hx : x ∈ A) : ¬ small A x x := by
  intro m
  apply s.many
  apply ((s.sparse x hx).union m).subset
  intro y hy
  by_cases p : good H x y
  · refine Or.inr ⟨hy, fun c => p.1 ?_⟩
    exact (toward (Commute.refl x)).mp c.symm
  exact Or.inl ⟨hy, p⟩

private lemma root (hx : x ∈ A) (ht : t ∈ closure H) : small A x t := by
  apply (s.sparse x hx).subset
  rintro i ⟨hi, n⟩
  refine ⟨hi, fun p => n (holds (H := closure H) ?_ ht)⟩
  rw [centralizer_closure]; exact p.2

private lemma pull (md : u ∈ D) (hu : small A x u) (nt : ¬ small A x t) :
    ¬ small A x (R u t) := by
  intro p
  have e := change hu p
  rw [s.twice md] at e
  exact nt e

private lemma finite (hx : x ∈ A) (ht : t ∈ D) (fin : (slice D H t).Finite) : small A x t := by
  apply ((s.sparse x hx).union (fin.image (fun u => R x (R t u)))).subset
  rintro y ⟨hy, n⟩
  by_cases p : good H x y
  · refine Or.inr ⟨R (R x y) t, ⟨s.mem _ ht, preserve p.2 t⟩, ?_⟩
    dsimp only
    rw [s.swap (s.mem _ (s.sub hy)) ht n, s.twice ht, s.twice (s.sub hx)]
  exact Or.inl ⟨hy, p⟩

private lemma axes {x y : G} (hx : x ∈ A) (hy : y ∈ A)
    (split : ∀ z ∈ A, good H x z ∨ good H y z) (ht : t ∈ D)
    (ctrl : controlled D H A t) : small A x t ∨ small A y t := by
  rcases ctrl with f | ⟨g, m, u⟩
  · exact Or.inl (s.finite hx ht f)
  have pull (i : G) (hi : i ∈ A) (h : good H i (R g t)) : small A i t := by
    have k := change (s.root hi (inv_mem m)) (s.other hi u h)
    simpa [R, mul_assoc] using k
  exact (split _ u).imp (pull x hx) (pull y hy)

private lemma disjoint (hx : x ∈ A) :
    ∃ y ∈ A, good H x y ∧ ∀ z ∈ A, good H x z ∨ good H y z := by
  have f : (⋃ u ∈ bad H A x, bad H A u).Finite :=
    (s.sparse x hx).biUnion (fun _ hu => s.sparse _ hu.1)
  obtain ⟨y, hy, n⟩ := Set.not_subset.mp (fun h => s.many (f.subset h))
  have claim (z : G) (hz : z ∈ A) (b : ¬ good H x z) : good H y z := by
    by_contra e
    exact n (Set.mem_biUnion (show z ∈ bad H A x from ⟨hz, b⟩) ⟨hy, fun p => e (s.sym hz hy p)⟩)
  exact ⟨y, hy, s.sym hy hx (claim x hx (fun p => p.1 (Commute.refl _))),
    fun z hz => or_iff_not_imp_left.mpr (claim z hz)⟩

private lemma next (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) :
    ∃ m ∈ A, good H x m ∧ good H y m ∧ good H z m := by
  have f := (s.sparse x hx).union ((s.sparse y hy).union (s.sparse z hz))
  obtain ⟨m, h, n⟩ := Set.not_subset.mp (fun p => s.many (f.subset p))
  exact ⟨m, h, by_contra fun p => n (Or.inl ⟨h, p⟩),
    by_contra fun p => n (Or.inr (Or.inl ⟨h, p⟩)), by_contra fun p => n (Or.inr (Or.inr ⟨h, p⟩))⟩

private lemma cross (hx : x ∈ A) (hy : y ∈ A) (xy : good H x y)
    (aH : a ∈ H) (bH : b ∈ H) (ax : ¬ Commute a x) (by' : ¬ Commute b y)
    (ay : ¬ Commute a (R b y)) : ¬ Commute (R a x) (R b y) := by
  have c : Commute x (R b y) := by
    rw [s.swap (s.base bH) (s.sub hy) by', ← shift y x (R y b), s.twice (s.sub hy)]
    exact holds (s.sym hx hy xy).2 bH
  rw [s.swap (s.base aH) (s.sub hx) ax, away c]
  exact ay

private lemma diff_move (hx : x ∈ A) (hy : y ∈ A) (hm : u ∈ A)
    (xm : good H x u) (ym : good H y u) (xy : good H x y)
    (aH : a ∈ H) (bH : b ∈ H) (adj : ¬ Commute (R a x) (R b y)) :
    ¬ Commute (R x u) (R (R a x) (R b y)) := by
  have equiv : R (R x u) (R b y) = R b y := by
    rw [distribute, fixed (holds xm.2 bH), fixed (s.outside hx hm hy xm xy (s.sym hy hm ym))]
  intro c
  have e := fixed c
  rw [s.swap (s.mem a (s.sub hx)) (s.mem b (s.sub hy)) adj, distribute (R x u),
    equiv, distribute (R x u), fixed (holds xm.2 aH), s.swapped hx hm xm] at e
  exact xm.1 (by rw [inj a (inj (R b y) e)])

private lemma double (hx : x ∈ A) (hy : y ∈ A) (xy : good H x y)
    (aH : a ∈ H) (bH : b ∈ H) (adj : ¬ Commute (R a x) (R b y))
    (eq : t = R (R a x) (R b y)) :
    ∃ w ∈ D, same H t w ∧ Commute w t ∧ small A x w ∧ small A y w := by
  obtain ⟨m, hm, xm, ym, _⟩ := s.next hx hy hx
  obtain ⟨n, hn, xn, yn, mn⟩ := s.next hx hy hm
  let i := R x m
  let k := R y n
  have im : i ∈ D := s.mem _ (s.sub hm)
  have km : k ∈ D := s.mem _ (s.sub hn)
  have d : t ∈ D := eq.symm ▸ s.mem _ (s.mem _ (s.sub hy))
  have fi : ¬ Commute i t := by rw [eq]; exact s.diff_move hx hy hm xm ym xy aH bH adj
  have fk : ¬ Commute k t := by
    rw [eq, s.swap (s.mem a (s.sub hx)) (s.mem b (s.sub hy)) adj]
    exact s.diff_move hy hx hn yn xn (s.sym hx hy xy) bH aH (fun e => adj e.symm)
  have iy : Commute i y := s.outside hx hm hy xm xy (s.sym hy hm ym)
  have ik : Commute i k := (iy.mul_right (s.outside hx hm hn xm xn mn)).mul_right iy.inv_right
  have both : Commute (R i (R k t)) t := by
    rw [← shift i (R i _) _, s.twice im, s.swap km d fk, s.swap im d fi, shift]; exact ik.symm
  have f : R i (R k t) = R (R a m) (R b n) := by
    have kx : Commute k x := s.outside hy hn hx yn (s.sym hx hy xy) (s.sym hx hn xn)
    have kn : R k y = n := s.swapped hy hn yn
    have ix : R i x = m := s.swapped hx hm xm
    have j : Commute i n := s.outside hx hm hn xm xn mn
    rw [eq, distribute k, distribute k, distribute k, fixed (holds yn.2 aH),
      fixed (holds yn.2 bH), kn, fixed kx, distribute i, distribute i, distribute i,
      fixed (holds xm.2 aH), fixed (holds xm.2 bH), ix, fixed j]
  refine ⟨_, s.mem i (s.mem k d), fun l hl => (preserve yn.2 t l hl).trans
    (preserve xm.2 (R k t) l hl), both, ?_⟩
  rw [f]
  have q (l : G) (hl : l ∈ A) (lm : good H l m) (ln : good H l n) :
      small A l (R (R a m) (R b n)) :=
    change (change (s.root hl (subset_closure aH)) (s.other hl hm lm))
      (change (s.root hl (subset_closure bH)) (s.other hl hn ln))
  exact ⟨q x hx xm xn, q y hy ym yn⟩

private lemma obstruction (aH : a ∈ H) (bH : b ∈ H)
    (m : ∀ x ∈ A, ¬ Commute a x ∧ ¬ Commute b x ∧ ¬ Commute a (R b x))
    (step : ∀ x ∈ A, ∀ y ∈ A, ¬ Commute (R a x) (R b y) →
      let t := R (R a x) (R b y)
      controlled D H A t ∨ ∃ g ∈ H, ¬ Commute g t ∧
        ∀ w ∈ D, same H t w → ¬ Commute w (R g t) → controlled D H A (R w (R g t))) : False := by
  obtain ⟨x, hx⟩ := s.many.nonempty
  obtain ⟨y, hy, xy, split⟩ := s.disjoint hx
  have adj := s.cross hx hy xy aH bH (m x hx).1 (m y hy).2.1 (m y hy).2.2
  let t := R (R a x) (R b y)
  have mx := s.mem a (s.sub hx)
  have my := s.mem b (s.sub hy)
  have mt : t ∈ D := s.mem _ my
  have tx : ¬ small A x t := by
    unfold t
    rw [s.swap mx my adj]
    exact s.pull my (change (s.root hx (subset_closure bH)) (s.other hx hy xy))
      (s.pull (s.base aH) (s.root hx (subset_closure aH)) (s.self hx))
  have ty : ¬ small A y t :=
    s.pull mx (change (s.root hy (subset_closure aH)) (s.other hy hx (s.sym hx hy xy)))
      (s.pull (s.base bH) (s.root hy (subset_closure bH)) (s.self hy))
  rcases step _ hx _ hy adj with safe | ⟨g, hg, gt, rule⟩
  · exact (s.axes hx hy split mt safe).elim tx ty
  obtain ⟨w, hw, same', wt, wx, wy⟩ := s.double hx hy xy aH bH adj (show t = _ from rfl)
  have p : ¬ Commute w (R g t) := by
    rw [s.swap (s.base hg) mt gt, toward wt.symm]
    exact fun c => gt ((same' _ hg).mpr c.symm)
  have wide (u : G) (hu : u ∈ A) (l : small A u w) (n : ¬ small A u t) :
      ¬ small A u (R w (R g t)) :=
    s.pull hw l (s.pull (s.base hg) (s.root hu (subset_closure hg)) n)
  exact (s.axes hx hy split (s.mem w (s.mem g mt)) (rule _ hw same' p)).elim
    (wide x hx wx tx) (wide y hy wy ty)

end Block

variable {L B : Set G}

private lemma sparse_of_tests (s : Reduced G D) (sub : A ⊆ D) (lh : L ⊆ H) (hd : H ⊆ D)
    (fl : L.Finite) (nl : L.Nonempty) (fb : B.Finite)
    (moves : ∀ h ∈ L, ∀ x ∈ A, ¬ Commute h x)
    (pair : ∀ h ∈ L, ∀ x ∈ A, ∀ y ∈ A, ¬ Commute x (R h y) → R x (R h y) ∈ B)
    (large : ∀ x ∈ A, ∀ y ∈ A, ¬ Commute x y →
      (∀ h ∈ L, Commute h (R x y)) → R x y ∈ B ∨ ∀ h ∈ H, Commute h (R x y))
    (x : G) (hx : x ∈ A) : (bad H A x).Finite := by
  have twice {k : G} (hk : k ∈ D) (u : G) : R k (R k u) = u := by
    change MulAut.conj k (MulAut.conj k u) = u
    rw [← MulAut.mul_apply, ← map_mul, ← pow_two, s.sq _ hk, map_one]
    rfl
  have fin : (⋃ h ∈ L, (R h) '' (R x '' B)).Finite :=
    fl.biUnion fun h _ => (fb.image (R x)).image (R h)
  apply ((fb.image (R x)).union fin).subset
  rintro y ⟨hy, notGood⟩
  by_cases n : ∃ h ∈ L, ¬ Commute x (R h y)
  · obtain ⟨h, hh, ne⟩ := n
    exact Or.inr (Set.mem_biUnion hh ⟨R h y, ⟨_, pair h hh x hx y hy ne,
      twice (sub hx) _⟩, twice (hd (lh hh)) _⟩)
  push Not at n
  have comm (h : G) (hh : h ∈ L) : Commute (R y x) h := by
    have e := n h hh
    change Commute x (h * y * h⁻¹) at e
    rw [s.cross h (hd (lh hh)) y (sub hy) (moves h hh y hy)] at e
    rw [← shift y (R y x) h, twice (sub hy)]
    exact e
  obtain ⟨i, hi⟩ := nl
  have xy : ¬ Commute x y := by
    intro c
    have e := comm i hi
    rw [fixed c.symm] at e
    exact moves i hi x hx e.symm
  have eq : R x y = R y x := s.cross _ (sub hx) _ (sub hy) xy
  rcases large x hx y hy xy (fun h hh => eq.symm ▸ (comm h hh).symm) with m | m
  · exact Or.inl ⟨_, m, twice (sub hx) _⟩
  exact (notGood ⟨xy, mem_centralizer_iff.mpr (fun h hh => (m h hh).eq)⟩).elim

/- Profile induction by two reflections. The set `B` contains the already finite
cases. In the last test the resulting point must be controlled either immediately,
or there must be a reflection moving it such that the test holds for every point
of the same profile not commuting with the reflected point. -/
public theorem finiteByTests (s : Reduced G D) (sub : A ⊆ D) (lh : L ⊆ H) (hd : H ⊆ D)
    (fl : L.Finite) (nl : L.Nonempty) (fb : B.Finite)
    (moves : ∀ h ∈ L, ∀ x ∈ A, ¬ Commute h x)
    (pair : ∀ h ∈ L, ∀ x ∈ A, ∀ y ∈ A, ¬ Commute x (h * y * h⁻¹) →
      x * (h * y * h⁻¹) * x⁻¹ ∈ B)
    (large : ∀ x ∈ A, ∀ y ∈ A, ¬ Commute x y →
      (∀ h ∈ L, Commute h (x * y * x⁻¹)) → x * y * x⁻¹ ∈ B ∨ ∀ h ∈ H, Commute h (x * y * x⁻¹))
    (aH : a ∈ H) (bH : b ∈ H)
    (m : ∀ x ∈ A, ¬ Commute a x ∧ ¬ Commute b x ∧ ¬ Commute a (b * x * b⁻¹))
    (step : ∀ x ∈ A, ∀ y ∈ A,
      let u := a * x * a⁻¹
      let v := b * y * b⁻¹
      ¬ Commute u v → let t := u * v * u⁻¹
      controlled D H A t ∨ ∃ g ∈ H, ¬ Commute g t ∧
        ∀ w ∈ D, same H t w → ¬ Commute w (g * t * g⁻¹) →
          controlled D H A (w * (g * t * g⁻¹) * w⁻¹)) : A.Finite := by
  by_contra h
  have largeBlock : Block D H A := ⟨s, sub, hd, h,
    fun x hx c => (m x hx).1 (holds c aH).symm,
    sparse_of_tests s sub lh hd fl nl fb moves pair large⟩
  exact largeBlock.obstruction aH bH m step

end Fibre

end MathlibExt.GroupTheory.ThreeTranspositions.Internal
