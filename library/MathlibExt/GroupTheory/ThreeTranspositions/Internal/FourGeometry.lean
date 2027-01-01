/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.ThreeTranspositions.Internal.FourRows
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Group.Commute.Defs
import Mathlib.Algebra.Group.Commute.Hom
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic.Group

/-!
# Local four-colour coordinates for a 3-transposition geometry
-/

namespace MathlibExt.GroupTheory.ThreeTranspositions.Internal.FourRows

variable {G : Type} [Group G] {D : Set G} {e x y z t : G}
  {j : G → G → Bool × Bool}

/- Points on lines through the base, excluding the base itself. -/
@[expose] public def near (D : Set G) (e : G) := {x | x ∈ D ∧ ¬ Commute e x}

private def R (g x : G) := g * x * g⁻¹

/- A pair of rows is jointly oriented on a plane. The other two directions on
that plane give the two complementary row combinations, up to constant terms. -/
@[expose] public def PlaneLaw (D : Set G) (e : G) (j : G → G → Bool × Bool) (x y : G) : Prop :=
  let w := x * y * x⁻¹
  let v := x * (e * y * e⁻¹) * x⁻¹
  (∀ k ∈ near D e, (j k x).2 = true ∨ (j k y).2 = true ∨
    (j k w).2 = true ∨ (j k v).2 = true) ∧
  ∃ a b c d, turn a (j x y) = (false, true) ∧ turn b (j y x) = (true, true) ∧
    ∀ t ∈ near D e,
      turn c (j w t) = mix (turn a (j x t)) (turn b (j y t)) ∧
      turn d (j v t) = mix (add (true, false) (turn b (j y t))) (turn a (j x t))

/- Local rows: binary labels record commutation with the row point or its mate,
while the other two labels give a choice of orientation at this row only. -/
public structure Coordinate (D : Set G) (e : G) (j : G → G → Bool × Bool) : Prop where
  zero : ∀ x ∈ near D e, ∀ t ∈ near D e, j x t = (false, false) ↔ Commute x t
  one : ∀ x ∈ near D e, ∀ t ∈ near D e, j x t = (true, false) ↔ Commute (e * x * e⁻¹) t
  rich : ∀ x ∈ near D e, ∃ y ∈ near D e, (j x y).2 = true
  planes : ∀ x ∈ near D e, ∀ y ∈ near D e, (j x y).2 = true → PlaneLaw D e j x y
  flip : ∀ x ∈ near D e, ∀ t ∈ near D e, ∀ u ∈ near D e, j x t = j x u →
    j (e * x * e⁻¹) t = j (e * x * e⁻¹) u
  transport : ∀ z ∈ D, Commute z e → ∀ x ∈ near D e, ∃ b, ∀ t ∈ near D e,
    j (z * x * z⁻¹) t = turn b (j x (z * t * z⁻¹))

private structure Space (D : Set G) (e : G) (j : G → G → Bool × Bool) : Prop
    extends Coordinate D e j where
  mem : e ∈ D
  stable : ∀ g, ∀ x ∈ D, R g x ∈ D
  sq : ∀ x ∈ D, x ^ 2 = 1
  swap : ∀ x ∈ D, ∀ y ∈ D, ¬ Commute x y → R x y = R y x
  sep : ∀ x ∈ D, ∀ y ∈ D, (∀ t ∈ D, Commute x t ↔ Commute y t) → x = y
  move : ∀ z ∈ D, ∃ x ∈ near D e, ¬ Commute z x

private lemma shift (g x y : G) : Commute (R g x) (R g y) ↔ Commute x y := by
  change Commute (MulAut.conj g x) (MulAut.conj g y) ↔ _
  simp only [Commute, SemiconjBy, ← map_mul, EmbeddingLike.apply_eq_iff_eq]

private lemma along {g x : G} : R g x = x ↔ Commute g x := by
  rw [R, mul_inv_eq_iff_eq_mul]; rfl

private lemma fixing {g x : G} (m : Commute g x) (y : G) : Commute x (R g y) ↔ Commute x y := by
  have h := shift g x y
  rwa [along.mpr m] at h

namespace Space

variable (s : Space D e j)
include s

private lemma twice (hx : x ∈ D) (y : G) : R x (R x y) = y := by
  change MulAut.conj x (MulAut.conj x y) = y
  rw [← MulAut.mul_apply, ← map_mul, ← pow_two, s.sq _ hx, map_one]
  rfl

private lemma lift (ce : Commute z e) (hx : x ∈ near D e) : R z x ∈ near D e :=
  ⟨s.stable _ _ hx.1, mt (fixing ce x).mp hx.2⟩

private lemma prime (hx : x ∈ near D e) : R e x ∈ near D e := s.lift (Commute.refl e) hx

private lemma binary (hx : x ∈ near D e) (hy : y ∈ near D e) : (j x y).2 = true ↔
    ¬ Commute x y ∧ ¬ Commute (R e x) y := by
  rw [← s.zero _ hx _ hy, R, ← s.one _ hx _ hy]
  exact (show ∀ v : Bool × Bool, v.2 = true ↔ v ≠ (false, false) ∧ v ≠ (true, false)
    by decide) _

private lemma rich_sym (hx : x ∈ near D e) (hy : y ∈ near D e) :
    (j x y).2 = true ↔ (j y x).2 = true := by
  rw [s.binary hx hy, s.binary hy hx, ← shift e (R e x) y, s.twice s.mem]
  exact and_congr (not_congr ⟨Commute.symm, Commute.symm⟩)
    (not_congr ⟨Commute.symm, Commute.symm⟩)

private lemma third (hx : x ∈ near D e) (hy : y ∈ near D e) (h : (j x y).2 = true) :
    R x y ∈ near D e ∧ (j x (R x y)).2 = true := by
  obtain ⟨m, n⟩ := (s.binary hx hy).mp h
  have nearw : R x y ∈ near D e := by
    refine ⟨s.stable x y hy.1, ?_⟩
    rw [← shift x e, s.twice hx.1, ← s.swap e s.mem _ hx.1 hx.2]
    exact n
  refine ⟨nearw, (s.binary hx nearw).mpr ⟨mt (fixing (Commute.refl x) y).mp m, ?_⟩⟩
  rw [s.swap e s.mem _ hx.1 hx.2, shift]; exact hy.2

private lemma second (hx : x ∈ near D e) (hy : y ∈ near D e) (h : (j x y).2 = true) :
    R x (R e y) ∈ near D e ∧ (j x (R x (R e y))).2 = true := by
  apply s.third hx (s.prime hy)
  rw [s.rich_sym hx (s.prime hy), s.binary (s.prime hy) hx, s.twice s.mem, and_comm,
    ← s.binary hy hx, ← s.rich_sym hx hy]
  exact h

private lemma support_aux (hx : x ∈ near D e) (ht : t ∈ near D e) (cz : Commute z e)
    (hz : z ∈ D) (mt : ¬ Commute z t) (rich : (j x t).2 = true) :
    j x t = j x (R z t) ↔ Commute z x := by
  have hu := s.lift cz ht
  have one : j t (R z t) = (true, false) := by
    apply (s.one _ ht _ hu).mpr
    change Commute (R e t) (R z t)
    rw [s.swap e s.mem _ ht.1 ht.2, s.swap z hz _ ht.1 mt, shift]; exact cz.symm
  obtain ⟨_, a, b, c, d, ha, _, law⟩ := s.planes _ hx _ ht rich
  have relation : Commute z x ↔ Commute (R x t) (R z t) := by
    rw [s.swap _ hx.1 _ ht.1 ((s.binary hx ht).mp rich).1, s.swap _ hz _ ht.1 mt, shift]
    exact ⟨Commute.symm, Commute.symm⟩
  rw [relation, ← s.zero _ (s.third hx ht rich).1 _ hu]
  have m : turn c (j (R x t) (R z t)) = mix (turn a (j x (R z t))) (turn b (j t (R z t))) :=
    (law _ hu).1
  rw [one, show turn b (true, false) = (true, false) from by cases b <;> rfl] at m
  have first : j x t = j x (R z t) ↔ turn a (j x t) = turn a (j x (R z t)) :=
    (show ∀ f v w, v = w ↔ turn f v = turn f w by decide) _ _ _
  have second : ∀ v, v = (false, false) ↔ turn c v = (false, false) :=
    (show ∀ f v, v = (false, false) ↔ turn f v = (false, false) by decide) c
  rw [first, ha, second, m]
  exact (show ∀ u, (false, true) = u ↔ mix u (true, false) = (false, false) by decide) _

private lemma support (hx : x ∈ near D e) (ht : t ∈ near D e) (cz : Commute z e)
    (hz : z ∈ D) : j x t = j x (R z t) ↔ R z x = x ∨ R z t = t := by
  by_cases m : Commute z t
  · simp [along.mpr m]
  rw [along, along, or_iff_left m]
  by_cases h : (j x t).2 = true
  · exact s.support_aux hx ht cz hz m h
  have hu := s.lift cz ht
  have rule {k : G} (kt : Commute k t) : Commute k (R z t) ↔ Commute z k := by
    rw [s.swap z hz _ ht.1 m, fixing kt.symm]
    exact ⟨Commute.symm, Commute.symm⟩
  rw [s.binary hx ht] at h
  by_cases xt : Commute x t
  · rw [(s.zero _ hx _ ht).mpr xt, eq_comm, s.zero _ hx _ hu, rule xt]
  have k : Commute (R e x) t := by_contra fun n => h ⟨xt, n⟩
  rw [(s.one _ hx _ ht).mpr k, eq_comm, s.one _ hx _ hu]
  exact (rule k).trans (fixing cz.symm _)

private lemma fixed_near (cz : Commute z e) (hz : z ∈ D) (ne : z ≠ e) :
    ∃ k ∈ near D e, R z k = k := by
  obtain ⟨a, ha, za⟩ := s.move z hz
  have exch (x y : G) (hx : x ∈ D) (hy : y ∈ D) (xa : ¬ Commute x a)
      (ya : ¬ Commute y a) : R a (R y (R x (R a x))) = y := by
    rw [← s.swap _ hx _ ha.1 xa, s.twice hx, s.swap _ hy _ ha.1 ya, s.twice ha.1]
  let w := fun u => R a (R z (R e (R a u)))
  have we : w e = z := exch e z s.mem hz ha.2 za
  have wz : w z = e := by
    have comm (u : G) : R z (R e u) = R e (R z u) := by
      change MulAut.conj z (MulAut.conj e u) = MulAut.conj e (MulAut.conj z u)
      rw [← MulAut.mul_apply, ← map_mul, cz.eq, map_mul, MulAut.mul_apply]
    unfold w; rw [comm]; exact exch z e hz s.mem za ha.2
  have sh (r t : G) : Commute (w r) (w t) ↔ Commute r t := by
    simp only [w, shift]
  by_contra! no
  apply ne
  apply s.sep _ hz _ s.mem
  intro u hu
  constructor
  · intro zu
    by_contra eu
    exact no u ⟨hu, eu⟩ (along.mpr zu)
  · intro eu
    by_contra zu
    apply no (w u)
    · refine ⟨s.stable _ _ (s.stable _ _ (s.stable _ _ (s.stable _ _ hu))), ?_⟩
      exact fun m => zu ((sh z u).mp (wz.symm ▸ m))
    · exact along.mpr (we ▸ (sh e u).mpr eu)

private lemma columns (hx : x ∈ near D e) (hy : y ∈ near D e)
    (same : ∀ t ∈ near D e, j t x = j t y) : x = y := by
  refine s.sep _ hx.1 _ hy.1 ?_
  intro t ht
  suffices Commute t x ↔ Commute t y from ⟨fun a => (this.mp a.symm).symm,
    fun a => (this.mpr a.symm).symm⟩
  by_cases te : Commute t e
  · obtain ⟨a, ha, ta⟩ := s.move _ ht
    have eq : j a (R t x) = j a (R t y) := by
      obtain ⟨b, f⟩ := s.transport _ ht te _ ha
      have h := same _ (s.lift te ha)
      change j (t * a * t⁻¹) x = j (t * a * t⁻¹) y at h
      rw [f _ hx, f _ hy, show ∀ b v w, turn b v = turn b w ↔ v = w by decide] at h
      exact h
    have h₁ := s.support ha hx te ht
    have h₂ := s.support ha hy te ht
    rw [along, along, or_iff_right ta] at h₁ h₂
    rw [← h₁, ← h₂, same _ ha, eq]
  have n : t ∈ near D e := ⟨ht, fun c => te c.symm⟩
  rw [← s.zero _ n _ hx, ← s.zero _ n _ hy, same _ n]

private lemma inside (hx : x ∈ near D e) (hy : y ∈ near D e) (m : R x y ∈ near D e)
    {u : G} (ht : t ∈ near D e) (hu : u ∈ near D e)
    (a : j x t = j x u) (b : j y t = j y u) : j (R x y) t = j (R x y) u := by
  by_cases xy : Commute x y
  · rwa [along.mpr xy]
  have h : (j x y).2 = true := by
    refine (s.binary hx hy).mpr ⟨xy, ?_⟩
    rw [s.swap _ s.mem _ hx.1 hx.2, ← shift x (R x e) y, s.twice hx.1]
    exact m.2
  obtain ⟨_, f, g, k, l, _, _, h⟩ := s.planes _ hx _ hy h
  have eq : turn k (j (R x y) t) = turn k (j (R x y) u) := by
    unfold R; rw [(h _ ht).1, (h _ hu).1, a, b]
  exact (show ∀ k v w, turn k v = turn k w → v = w by decide) _ _ _ eq

omit s in
private lemma lin_turn : ∀ b v w, turn b (add v w) = add (turn b v) (turn b w) := by decide

omit s in
private lemma lin_mix (a b c d : Bool × Bool) :
    add (mix a b) (mix c d) = mix (add a c) (add b d) := by
  rcases a with ⟨a₁, a₂⟩
  rcases b with ⟨b₁, b₂⟩
  rcases c with ⟨c₁, c₂⟩
  rcases d with ⟨d₁, d₂⟩
  simp only [mix, add, Bool.xor_left_comm, Bool.xor_comm]

private lemma finite (S : Set G) (fs : S.Finite) (sub : S ⊆ near D e)
    (gen : ∀ W : Set G, S ⊆ W → (∀ x ∈ S, ∀ y ∈ W, R x y ∈ W) → D ⊆ W) :
    D.Finite := by
  let U := {x : D | x.val ∈ near D e}
  let r (x y : D) : D := ⟨R x y, s.stable _ _ y.property⟩
  let J (x t : U) := j x.val.val t.val.val
  let E : D := ⟨e, s.mem⟩
  let lift (x : G) (hx : x ∈ near D e) : U := ⟨⟨x, hx.1⟩, hx⟩
  let A := {x : U | x.val.val ∈ S}
  have fA : A.Finite := fs.preimage (fun x _ y _ eq => Subtype.ext (Subtype.ext eq))
  have en : E ∉ U := fun h => h.2 (Commute.refl _)
  apply Set.finite_coe_iff.mp
  refine finiteOfFourRows U r E en J A fA (fun x y => s.rich_sym x.property y.property)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x
    obtain ⟨y, hy, m⟩ := s.rich _ x.property
    exact ⟨lift y hy, m⟩
  · intro x y rich
    obtain ⟨hw, xw⟩ := s.third x.property y.property rich
    obtain ⟨hv, xv⟩ := s.second x.property y.property rich
    obtain ⟨cov, a, b, c, d, _, _, law⟩ := s.planes _ x.property _ y.property rich
    refine ⟨lift _ hw, lift _ hv, xw, xv, fun k => cov _ k.property, a, b, c, d, ?_⟩
    intro t u
    obtain ⟨wt, vt⟩ := law _ t.property
    obtain ⟨wu, vu⟩ := law _ u.property
    dsimp only [J, lift, R]
    constructor
    · rw [lin_turn c, wt, wu, lin_mix, lin_turn a, lin_turn b]
    · rw [lin_turn d, vt, vu, lin_mix, lin_turn a, lin_turn b,
        show ∀ v w, add (add (true, false) v) (add (true, false) w) = add v w by decide]
  · intro x y same
    exact Subtype.ext (Subtype.ext (s.columns x.property y.property (fun i hi => same (lift i hi))))
  · intro x
    exact ⟨lift _ (s.prime x.property), Subtype.ext (s.swap _ x.val.property _ s.mem
      (fun h => x.property.2 h.symm)), fun t u => s.flip _ x.property _ t.property _ u.property⟩
  · intro x y h t u
    exact s.inside x.property y.property h t.property u.property
  · intro z hz ne
    have ce : Commute z.val e := by_contra fun m => hz ⟨z.property, fun c => m c.symm⟩
    let g (x : U) := lift _ (s.lift ce x.property)
    obtain ⟨k, hk, fix⟩ := s.fixed_near ce z.property (fun h => ne (Subtype.ext h))
    refine ⟨g, fun t => Subtype.ext (Subtype.ext (s.twice z.property _)),
      ⟨lift k hk, Subtype.ext (Subtype.ext fix)⟩, ?_, ?_, ?_, ?_⟩
    · intro x
      obtain ⟨b, tr⟩ := s.transport _ z.property ce _ x.property
      exact ⟨b, fun t => tr _ t.property⟩
    · intro x t
      have same (v : U) : R z.val v.val.val = v.val.val ↔ g v = v :=
        ⟨fun h => Subtype.ext (Subtype.ext h), fun h => congrArg (fun q : U => q.val.val) h⟩
      exact (s.support x.property t.property ce z.property).trans (or_congr (same x) (same t))
    · intro x y heq
      have e' : z.val = R x.val.val y.val.val := congrArg Subtype.val heq
      have xy : ¬ Commute x.val.val y.val.val := fun h => hz (by
        change z.val ∈ near D e; rw [e', along.mpr h]; exact y.property)
      refine ⟨Subtype.ext (Subtype.ext ?_), fun h => xy (by rw [h])⟩
      change R z.val x.val.val = y.val.val
      rw [s.swap _ z.property _ x.val.property, e', s.twice x.val.property]
      intro h
      apply xy
      rw [e', ← shift x.val.val (R _ _) _, s.twice x.val.property,
        along.mpr (Commute.refl _)] at h
      exact h.symm
    · intro x
      by_cases h : Commute x.val.val z.val
      · exact Or.inl (Subtype.ext (along.mpr h))
      exact Or.inr (Subtype.ext (s.swap _ x.val.property _ z.property h))
  · intro W _ start step y
    let W' := (Subtype.val : D → G) '' W
    have st : S ⊆ W' := fun x hx => ⟨(lift x (sub hx)).val, start _ hx, rfl⟩
    have action : ∀ x ∈ S, ∀ z ∈ W', R x z ∈ W' := by
      rintro x hx _ ⟨v, hv, rfl⟩
      exact ⟨_, step (lift x (sub hx)) hx v hv, rfl⟩
    obtain ⟨v, hv, eq⟩ := gen W' st action y.property
    exact Subtype.val_injective eq ▸ hv

end Space

open Subgroup

/- In a separated reflection system generated by a finite set of points, local
four-colour coordinates at a normally generating point force finiteness. -/
public theorem finiteOfCoordinate (he : e ∈ D)
    (stable : ∀ g : G, ∀ x ∈ D, g * x * g⁻¹ ∈ D)
    (sq : ∀ x ∈ D, x ^ 2 = 1)
    (cross : ∀ x ∈ D, ∀ y ∈ D, ¬ Commute x y → x * y * x⁻¹ = y * x * y⁻¹)
    (sep : ∀ x ∈ D, ∀ y ∈ D, (∀ t ∈ D, Commute x t ↔ Commute y t) → x = y)
    (gen : closure D = ⊤) (normal : ∀ H : Subgroup G, H.Normal → e ∈ H → H = ⊤)
    (move : ∀ x ∈ D, ∃ g : G, ¬ Commute x g)
    (support : ∀ N : Set G, closure N = ⊤ → ∃ S : Set G, S.Finite ∧ S ⊆ N ∧ closure S = ⊤)
    (coord : Coordinate D e j) : D.Finite := by
  have moves (U : Set G) (hu : closure U = ⊤) (z : G) (hz : z ∈ D) :
      ∃ x ∈ U, ¬ Commute z x := by
    by_contra! h
    have c : z ∈ centralizer U := mem_centralizer_iff.mpr fun x hx => (h x hx).symm.eq
    rw [← centralizer_closure, hu] at c
    obtain ⟨g, n⟩ := move z hz
    exact n (show Commute g z from mem_centralizer_iff.mp c g (mem_top _)).symm
  have full : closure (near D e) = ⊤ := by
    let H := closure (near D e)
    apply normal H
    · rw [← normalizer_eq_top_iff, eq_top_iff, ← gen]
      apply (closure_le _).mpr
      intro x hx
      by_cases ne : Commute x e
      · have acts (g : G) (ce : Commute g e) (y : G) (hy : y ∈ H) : g * y * g⁻¹ ∈ H := by
          have le : H ≤ H.comap (MulAut.conj g).toMonoidHom := by
            apply (closure_le _).mpr
            intro u hu
            exact subset_closure (k := near D e) ⟨stable g u hu.1, mt (fixing ce u).mp hu.2⟩
          exact le hy
        apply mem_normalizer_iff.mpr
        intro y
        exact ⟨acts x ne y, fun m => by simpa [mul_assoc] using acts x⁻¹ ne.inv_left _ m⟩
      exact le_normalizer (subset_closure (k := near D e) ⟨hx, fun c => ne c.symm⟩)
    · obtain ⟨x, hx, ex⟩ := moves D gen e he
      have a : x ∈ H := subset_closure (k := near D e) ⟨hx, ex⟩
      have b : R e x ∈ H := subset_closure (k := near D e)
        ⟨stable e x hx, mt (fixing (Commute.refl _) _).mp ex⟩
      rw [R, cross e he _ hx ex] at b
      simpa [mul_assoc] using H.mul_mem (H.mul_mem (H.inv_mem a) b) a
  have s : Space D e j := ⟨coord, he, stable, sq, cross, sep, moves _ full⟩
  obtain ⟨S, fs, sub, genS⟩ := support _ full
  apply s.finite S fs sub
  intro W st step t ht
  obtain ⟨x, hx, n⟩ := moves S genS t ht
  have orbit (g : G) : R g x ∈ W := by
    have m : g ∈ closure S := by rw [genS]; exact mem_top _
    induction m using closure_induction_left with
    | one => simpa [R] using st hx
    | mul_left y hy g _ ih => simpa [R, mul_assoc] using step _ hy _ ih
    | inv_mul_cancel y hy g _ ih =>
      have i : y⁻¹ = y := inv_eq_of_mul_eq_one_right
        (by simpa only [pow_two] using sq _ (sub hy).1)
      rw [i]
      simpa [R, mul_assoc] using step _ hy _ ih
  have q := orbit (x * t)
  rw [show R (x * t) x = R x (R t x) by simp [R, mul_assoc],
    s.swap _ ht _ (sub hx).1 n, s.twice (sub hx).1] at q
  exact q

namespace Phase

private def code (a b c d f g : Bool) : Bool :=
  ((a ^^ b ^^ c) && !(a && b && c)) || (d && f && g)

private def line (a b c : Bool) : Bool :=
  !((a && b && !c) || (a && c && !b) || (b && c && !a))

private def test (x X y Y w W v V : Bool) : Bool :=
  !(x && X || y && Y || w && W || v && V) &&
  line x y w && line X Y W && line x Y v && line X y V &&
  line w X v && line W x V && line w Y V && line W y v

private def fill (x X phase : Bool) := if x then (false, false) else
  if X then (true, false) else (phase, true)

private lemma calculation : ∀ x X y Y w W v V : Bool,
    test x X y Y w W v V = true → (x || X || y || Y || w || W || v || V) = true →
    let a := fill x X (!code y v W Y V w)
    let b := fill y Y (code x V W X v w)
    let c := fill w W (!code x v Y X V y)
    let d := fill v V (code x w y X W Y)
    (a.2 = true ∨ b.2 = true ∨ c.2 = true ∨ d.2 = true) ∧
      c = mix a b ∧ d = mix (add (true, false) b) a := by decide

open Classical in
private noncomputable def hit (t x : G) : Bool := decide (Commute x t)

private lemma hit_iff (t x : G) : hit t x = true ↔ Commute x t := by
  simp [hit]

private def pair (e x y : G) : Prop := ¬ Commute x y ∧ ¬ Commute (R e x) y

private noncomputable def same (e x y t : G) : Bool :=
  code (hit t y) (hit t (R x (R e y))) (hit t (R e (R x y))) (hit t (R e y))
    (hit t (R e (R x (R e y)))) (hit t (R x y))

private noncomputable def seen (e x y t : G) : Bool :=
  let p := fun a => hit t a || hit t (R e a)
  p x || p y || p (R x y) || p (R x (R e y))

private structure Data (D : Set G) (e : G) (b : G → G → Bool) : Prop where
  mem : e ∈ D
  stable : ∀ g, ∀ x ∈ D, R g x ∈ D
  sq : ∀ x ∈ D, x ^ 2 = 1
  swap : ∀ x ∈ D, ∀ y ∈ D, ¬ Commute x y → R x y = R y x
  nonempty : ∀ x ∈ near D e, ∀ y ∈ near D e, pair e x y →
    ∀ t ∈ near D e, seen e x y t = true
  orient : ∀ x ∈ near D e, ∀ y ∈ near D e, pair e x y →
    ∀ t ∈ near D e, pair e x t → (b x y == b x t) = same e x y t

private noncomputable def label (e : G) (b : G → G → Bool) (x t : G) :=
  fill (hit t x) (hit t (R e x)) (b x t)

variable {b : G → G → Bool}

namespace Data

variable (s : Data D e b)
include s

private lemma twice (hx : x ∈ D) (t : G) : R x (R x t) = t := by
  change MulAut.conj x (MulAut.conj x t) = t
  rw [← MulAut.mul_apply, ← map_mul, ← pow_two, s.sq _ hx, map_one]
  rfl

private lemma lift (cz : Commute z e) (hx : x ∈ near D e) : R z x ∈ near D e :=
  ⟨s.stable z x hx.1, mt (fixing cz x).mp hx.2⟩

private lemma prime (hx : x ∈ near D e) : R e x ∈ near D e := s.lift (Commute.refl e) hx

private lemma sym (x y : G) : pair e x y ↔ pair e y x := by
  rw [pair, pair, ← shift e (R e x) y, s.twice s.mem]
  exact and_congr (not_congr ⟨Commute.symm, Commute.symm⟩)
    (not_congr ⟨Commute.symm, Commute.symm⟩)

private lemma mate (x y : G) : pair e (R e x) y ↔ pair e x y := by
  rw [pair, s.twice s.mem, and_comm]; rfl

private lemma pair_mate (x y : G) : pair e x (R e y) ↔ pair e x y := by
  rw [s.sym, s.mate, s.sym y x]

private lemma side (hx : x ∈ near D e) (hy : y ∈ near D e) (h : pair e x y) :
    R x y ∈ near D e ∧ pair e x (R x y) := by
  have h₁ : ¬ Commute e (R x y) := by
    rw [← shift x e, s.twice hx.1, ← s.swap e s.mem _ hx.1 hx.2]; exact h.2
  refine ⟨⟨s.stable _ _ hy.1, h₁⟩, mt (fixing (Commute.refl x) y).mp h.1, ?_⟩
  rw [s.swap e s.mem _ hx.1 hx.2, shift]; exact hy.2

private lemma test_line (hx : x ∈ D) (hy : y ∈ D) (ne : ¬ Commute x y) (u : G)
    (eq : R x y = u) (t : G) : line (hit t x) (hit t y) (hit t u) = true := by
  have f (x y : G) (cx : Commute x t) (cy : Commute y t) : Commute (R x y) t :=
    (cx.mul_left cy).mul_left cx.inv_left
  have a : R x u = y := by rw [← eq, s.twice hx]
  have c : R y u = x := by rw [← eq, s.swap x hx y hy ne, s.twice hy]
  apply (show ∀ i j k, (i = true → j = true → k = true) →
    (i = true → k = true → j = true) → (j = true → k = true → i = true) →
    line i j k = true by decide)
  · simp only [hit_iff]; intro l m; rw [← eq]; exact f _ _ l m
  · simp only [hit_iff]; intro l m; rw [← a]; exact f _ _ l m
  · simp only [hit_iff]; intro l m; rw [← c]; exact f _ _ l m

private lemma single (hx : x ∈ near D e) (ht : t ∈ near D e) :
    (hit t x && hit t (R e x)) = false := by
  by_contra! h
  have hh : (hit t x && hit t (R e x)) = true := by simpa using h
  rw [Bool.and_eq_true, hit_iff, hit_iff, s.swap e s.mem _ hx.1 hx.2] at hh
  exact ht.2 ((fixing hh.1 e).mp hh.2.symm).symm

omit s in
private lemma rich_iff (x t : G) : (label e b x t).2 = true ↔ pair e x t := by
  simp only [label, fill, pair]
  split_ifs <;> simp_all only [hit_iff, not_true_eq_false,
    not_false_eq_true, true_and, false_and, and_false]

omit s in
private lemma conj (z x y : G) : R z (R x y) = R (R z x) (R z y) := by simp [R, mul_assoc]

private lemma shadow (hx : x ∈ near D e) (hy : y ∈ near D e) (xy : pair e x y) :
    R y (R e x) = R e (R x (R e y)) := by
  rw [conj e x (R e y), s.twice s.mem, s.swap _ (s.prime hx).1 _ hy.1 xy.2]

private lemma corner (hx : x ∈ near D e) (hy : y ∈ near D e) (_xy : pair e x y) :
    R (R x y) (R e x) = R x (R e y) := by
  rw [s.swap e s.mem _ hx.1 hx.2, ← conj, ← s.swap _ s.mem _ hy.1 hy.2]

private lemma marks (hx : x ∈ near D e) (hy : y ∈ near D e) (xy : pair e x y)
    (ht : t ∈ near D e) :
    let w := R x y
    let v := R x (R e y)
    test (hit t x) (hit t (R e x)) (hit t y) (hit t (R e y)) (hit t w) (hit t (R e w))
      (hit t v) (hit t (R e v)) = true := by
  let w := R x y
  let v := R x (R e y)
  obtain ⟨hw, xw⟩ := s.side hx hy xy
  have xy' := (s.pair_mate x y).mpr xy
  have hx' := s.prime hx
  have hy' := s.prime hy
  have hv := (s.side hx hy' xy').1
  have wX := s.corner hx hy xy
  have wY : R w (R e y) = R e v := by
    rw [← s.shadow hx hy xy, ← s.corner hy hx ((s.sym x y).mp xy)]
    unfold w; rw [s.swap _ hx.1 _ hy.1 xy.1]
  have wy := (s.side hy hx ((s.sym x y).mp xy)).2
  rw [← s.swap _ hx.1 _ hy.1 xy.1] at wy
  have mirror {a b c : G} (ha : a ∈ near D e) (hb : b ∈ near D e)
      (n : ¬ Commute a b) (f : R a b = c) :
      line (hit t (R e a)) (hit t (R e b)) (hit t (R e c)) = true :=
    s.test_line (s.prime ha).1 (s.prime hb).1 (mt (shift e a b).mp n) _
      (by rw [← conj, f]) _
  have e1 := mirror hx hy' xy'.1 (show R x (R e y) = v from rfl)
  have e2 := mirror hw hx' (fun h => xw.2 h.symm) wX
  have e3 := mirror hw hy' (fun h => wy.2 h.symm) wY
  rw [s.twice s.mem] at e1 e2
  rw [s.twice s.mem, s.twice s.mem] at e3
  dsimp only
  simp only [test, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, s.test_line hx.1 hy.1 xy.1 _ rfl t⟩,
    mirror hx hy xy.1 rfl⟩, s.test_line hx.1 hy'.1 xy'.1 _ rfl t⟩, e1⟩,
    s.test_line hw.1 hx'.1 (fun h => xw.2 h.symm) _ wX t⟩, e2⟩,
    s.test_line hw.1 hy'.1 (fun h => wy.2 h.symm) _ wY t⟩, e3⟩
  rw [s.single hx ht, s.single hy ht, s.single hw ht, s.single hv ht]
  rfl

private lemma paint (hx : x ∈ near D e) (hy : y ∈ near D e) (xy : pair e x y)
    (ht : t ∈ near D e) (i : Bool) :
    turn (b x y ^^ i) (label e b x t) =
      fill (hit t x) (hit t (R e x)) (i ^^ !same e x y t) := by
  by_cases m : pair e x t
  · have a := s.orient x hx y hy xy t ht m
    rw [label, ← a]
    exact (show ∀ d f i h k, turn (d ^^ i) (fill h k f) =
      fill h k (i ^^ !(d == f)) by decide) _ _ _ _ _
  have k : ¬ (hit t x ≠ true ∧ hit t (R e x) ≠ true) := by
    simpa only [ne_eq, hit_iff, pair] using m
  unfold label
  unfold fill
  split_ifs <;> first | (cases (b x y ^^ i) <;> rfl) | tauto

private lemma law (hx : x ∈ near D e) (hy : y ∈ near D e) (xy : pair e x y) :
    PlaneLaw D e (label e b) x y := by
  let w := R x y
  let v := R x (R e y)
  obtain ⟨hw, xw⟩ := s.side hx hy xy
  have xy' := (s.pair_mate x y).mpr xy
  obtain ⟨hv, xv⟩ := s.side hx (s.prime hy) xy'
  have yx := (s.sym _ _).mp xy
  have wx := (s.sym _ _).mp xw
  have vx := (s.sym _ _).mp xv
  have wx₁ : R w x = y := by rw [← s.swap _ hx.1 _ hw.1 xw.1, s.twice hx.1]
  have vx₁ : R v x = R e y := by rw [← s.swap _ hx.1 _ hv.1 xv.1, s.twice hx.1]
  have vx₂ : R v (R e x) = w := by
    have q := s.corner hx (s.prime hy) xy'
    rw [s.twice s.mem] at q
    exact q
  have result (t : G) (ht : t ∈ near D e) := by
    have se := s.nonempty x hx y hy xy t ht
    simp only [seen, Bool.or_assoc] at se
    have eq := calculation _ _ _ _ _ _ _ _ (s.marks hx hy xy ht)
      (by simpa only [Bool.or_assoc] using se)
    exact eq
  constructor
  · intro k hk
    obtain ⟨q, _⟩ := result k hk
    have bit (i j f : Bool) : (fill i j f).2 = true ↔ i ≠ true ∧ j ≠ true := by
      revert i j f; decide
    simp only [bit, ne_eq, hit_iff] at q
    simp only [rich_iff, s.sym k]
    exact q
  refine ⟨b x y ^^ false, b y x ^^ true, b w x ^^ false, b v x ^^ true, ?_, ?_, ?_⟩
  · have l : hit y x = false := Bool.eq_false_iff.mpr (mt (hit_iff _ _).mp xy.1)
    have m : hit y (R e x) = false := Bool.eq_false_iff.mpr (mt (hit_iff _ _).mp xy.2)
    rw [label, l, m]; cases b x y <;> rfl
  · have l : hit x y = false := Bool.eq_false_iff.mpr (mt (hit_iff _ _).mp yx.1)
    have m : hit x (R e y) = false := Bool.eq_false_iff.mpr (mt (hit_iff _ _).mp yx.2)
    rw [label, l, m]; cases b y x <;> rfl
  · intro t ht
    let X := turn (b x y ^^ false) (label e b x t)
    let Y := turn (b y x ^^ true) (label e b y t)
    change turn (b w x ^^ false) (label e b w t) = mix X Y ∧
      turn (b v x ^^ true) (label e b v t) = mix (add (true, false) Y) X
    unfold X Y
    rw [s.paint hx hy xy ht, s.paint hy hx yx ht, s.paint hw hx wx ht, s.paint hv hx vx ht]
    have s₁ : R y x = w := (s.swap _ hx.1 _ hy.1 xy.1).symm
    have s₂ : R y (R e x) = R e v := s.shadow hx hy xy
    have s₃ : R w (R e x) = v := s.corner hx hy xy
    dsimp only [w, v] at s₃ wx₁ vx₁ vx₂
    simp only [same, s₁, s₂, s₃, wx₁, vx₁, vx₂, s.twice s.mem, Bool.false_xor,
      Bool.true_xor, Bool.not_not]
    exact (result t ht).2

private lemma partner (h : ∃ x ∈ near D e, ∃ y ∈ near D e, pair e x y)
    (ht : t ∈ near D e) : ∃ y ∈ near D e, pair e t y := by
  obtain ⟨x, hx, y, hy, xy⟩ := h
  have a := (s.law hx hy xy).1 _ ht
  simp only [rich_iff] at a
  rcases a with a | a | a | a
  · exact ⟨_, hx, a⟩
  · exact ⟨_, hy, a⟩
  · exact ⟨_, (s.side hx hy xy).1, a⟩
  · exact ⟨_, (s.side hx (s.prime hy) ((s.pair_mate _ _).mpr xy)).1, a⟩

private lemma prime_same (x y t : G) : same e (R e x) y t = same e x y t := by
  have q : R (R e x) y = R e (R x (R e y)) := by rw [conj e x, s.twice s.mem]
  rw [same, same, ← conj e x y, q, s.twice s.mem, s.twice s.mem]
  exact (show ∀ a b c d f g, code a b c d f g = code a c b d g f by decide) _ _ _ _ _ _

private lemma flip (hx : x ∈ near D e) (hy : y ∈ near D e) (xy : pair e x y)
    {u : G} (ht : t ∈ near D e) (hu : u ∈ near D e)
    (eq : label e b x t = label e b x u) : label e b (R e x) t = label e b (R e x) u := by
  have h := congrArg (turn (b x y ^^ false)) eq
  rw [s.paint hx hy xy ht, s.paint hx hy xy hu] at h
  have m := (s.mate _ _).mpr xy
  apply (show ∀ f v w, turn f v = turn f w → v = w by decide) (b (R e x) y ^^ false)
  rw [s.paint (s.prime hx) hy m ht, s.paint (s.prime hx) hy m hu, s.twice s.mem,
    s.prime_same, s.prime_same]
  exact (show ∀ a b c d q r, (a && b) = false → (c && d) = false → fill a b q = fill c d r →
    fill b a q = fill d c r by decide) _ _ _ _ _ _ (s.single hx ht) (s.single hx hu) h

omit s in
private lemma moved_hit (z x t : G) : hit (R z t) (R z x) = hit t x := by
  rw [Bool.eq_iff_iff, hit_iff, hit_iff, shift]

omit s in
private lemma moved_same (z : G) (cz : Commute z e) (x y t : G) :
    same e (R z x) (R z y) (R z t) = same e x y t := by
  have move (a : G) : R e (R z a) = R z (R e a) := by rw [conj z e, along.mpr cz]
  simp only [same, move, ← conj z, moved_hit]

private lemma transport (hx : x ∈ near D e) (hy : y ∈ near D e) (xy : pair e x y)
    (hz : z ∈ D) (cz : Commute z e) : ∃ k, ∀ t ∈ near D e,
    label e b (R z x) t = turn k (label e b x (R z t)) := by
  have move (a : G) : R e (R z a) = R z (R e a) := by rw [conj z e, along.mpr cz]
  have m : pair e (R z x) (R z y) := by rwa [pair, move, shift, shift]
  let a := b (R z x) (R z y) ^^ false
  let d := b x y ^^ false
  refine ⟨a ^^ d, ?_⟩
  intro t ht
  apply (show ∀ a d u v, turn a u = turn d v → u = turn (a ^^ d) v by decide) a d
  dsimp only [a, d]
  rw [s.paint (s.lift cz hx) (s.lift cz hy) m ht, s.paint hx hy xy (s.lift cz ht)]
  have r (v : G) : hit t (R z v) = hit (R z t) v := by
    rw [← moved_hit z v (R z t), s.twice hz]
  have h := moved_same z cz x y (R z t)
  rw [s.twice hz] at h
  rw [move, r, r, h]

private lemma coord (h : ∃ x ∈ near D e, ∃ y ∈ near D e, pair e x y) :
    Coordinate D e (label e b) := by
  constructor
  · intro x _ t _
    rw [label, ← hit_iff]
    exact (show ∀ a b i, fill a b i = (false, false) ↔ a = true by decide) _ _ _
  · intro x hx t ht
    change label e b x t = (true, false) ↔ Commute (R e x) t
    rw [label, ← hit_iff]
    exact (show ∀ a b i, (a && b) = false → (fill a b i = (true, false) ↔ b = true)
      by decide) _ _ _ (s.single hx ht)
  · intro x hx
    obtain ⟨y, hy, xy⟩ := s.partner h hx
    exact ⟨y, hy, (rich_iff _ _).mpr xy⟩
  · exact fun _ hx _ hy a => s.law hx hy ((rich_iff _ _).mp a)
  · intro x hx t ht u hu
    obtain ⟨y, hy, xy⟩ := s.partner h hx
    exact s.flip hx hy xy ht hu
  · intro z hz cz x hx
    obtain ⟨y, hy, xy⟩ := s.partner h hx
    exact s.transport hx hy xy hz cz

end Data

end Phase

open Classical in
/- The two local incidence tests at `e`: every test point on a line through `e`
has a commuting point in each affine plane there, and comparisons between parallel
lines give a consistent two-colouring at each line. -/
@[expose] public noncomputable def AlignedAt (D : Set G) (e : G) : Prop :=
  let r (a b : G) := a * b * a⁻¹
  let rich (a b : G) := ¬ Commute a b ∧ ¬ Commute (r e a) b
  let mark (t x : G) : Bool := decide (Commute x t)
  let count (a b c d f g : Bool) := ((a ^^ b ^^ c) && !(a && b && c)) || (d && f && g)
  let comp (x y t : G) := count (mark t y) (mark t (r x (r e y))) (mark t (r e (r x y)))
    (mark t (r e y)) (mark t (r e (r x (r e y)))) (mark t (r x y))
  ∀ x ∈ near D e, ∀ y ∈ near D e, rich x y → ∀ t ∈ near D e,
    let p := fun a => mark t a || mark t (r e a)
    (p x || p y || p (r x y) || p (r x (r e y))) = true ∧
    (rich x t → ∀ u ∈ near D e, rich x u → (comp x y t == comp x y u) = comp x t u)

/- An aligned base on a full triangle yields four-valued local coordinates. -/
public theorem coordinateOfAligned (he : e ∈ D)
    (stable : ∀ g : G, ∀ x ∈ D, g * x * g⁻¹ ∈ D)
    (sq : ∀ x ∈ D, x ^ 2 = 1)
    (cross : ∀ x ∈ D, ∀ y ∈ D, ¬ Commute x y → x * y * x⁻¹ = y * x * y⁻¹)
    {a b : G} (ha : a ∈ D) (hb : b ∈ D) (ea : ¬ Commute e a) (eb : ¬ Commute e b)
    (ab : ¬ Commute a b) (et : ¬ Commute (e * a * e⁻¹) b) (ok : AlignedAt D e) :
    ∃ j : G → G → Bool × Bool, Coordinate D e j := by
  classical
  have h (x : G) : ∃ q : G → Bool, x ∈ near D e → ∀ y ∈ near D e, Phase.pair e x y →
      ∀ t ∈ near D e, Phase.pair e x t → (q y == q t) = Phase.same e x y t := by
    by_cases rich : ∃ w ∈ near D e, Phase.pair e x w
    · obtain ⟨w, hw, xw⟩ := rich
      exact ⟨Phase.same e x w, fun hx y hy xy t ht xt => (ok x hx w hw xw y hy).2 xy t ht xt⟩
    exact ⟨fun _ => false, fun _ y hy xy => (rich ⟨y, hy, xy⟩).elim⟩
  choose q hq using h
  have data : Phase.Data D e q := ⟨he, stable, sq, cross,
    fun x hx y hy xy t ht => (ok x hx y hy xy t ht).1, hq⟩
  exact ⟨_, data.coord ⟨a, ⟨ha, ea⟩, b, ⟨hb, eb⟩, ab, et⟩⟩

end MathlibExt.GroupTheory.ThreeTranspositions.Internal.FourRows
