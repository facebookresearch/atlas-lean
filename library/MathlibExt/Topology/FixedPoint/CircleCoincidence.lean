/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.CircleDegree
public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Tactic

/-! # Nielsen coincidence classes on the circle

Two coincidences of circle maps are equivalent if they are joined by a path whose images are
homotopic with both endpoints fixed. For a chosen pair of real lifts, the integer difference
at a coincidence gives a label modulo the difference of degrees. These labels detect exactly
the path-defined relation. When the degrees differ all labels occur; when they agree the
original coincidence set need not be empty, but representatives without coincidences exist.
The degree is `AddCircle.circleMapDegree`, which equals $F(1)-F(0)$ for every real lift $F$.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's
  online edition, §1.1, Theorem 1.7, pp. 29–30, for winding by lift endpoints. §2.2, degree
  property (g), pp. 134–135, gives a fixed-point obstruction; its Lefschetz deduction is posed as
  an exercise in §2.C, Exercise 2, p. 184. These are background, not a source for the
  coincidence-class classification below.
-/

noncomputable section

open Function Set Topology FundamentalGroup
open AddCircle (circleMapDegree circleMapDegree_eq_lift)
open scoped unitInterval

namespace CircleCoincidence

private abbrev π : C(ℝ, UnitAddCircle) := ⟨(↑), continuous_quotient_mk'⟩
variable (f g : C(UnitAddCircle, UnitAddCircle))

public abbrev RealLift := {F : C(ℝ, ℝ) // ∀ r : ℝ, (F r : UnitAddCircle) = f r}

private def someLift : RealLift f := by
  let a := (AddCircle.equivIco 1 0 (f (π 0))).val
  have ha : π a = f (π 0) := AddCircle.coe_equivIco ..
  let h := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
    (f.comp π) 0 a ha
  exact ⟨h.exists.choose, fun r ↦ congrFun h.exists.choose_spec.2 r⟩

private lemma π_shift (r : ℝ) (k : ℤ) : π (r + k) = π r := by
  change (↑(r + k) : UnitAddCircle) = _
  rw [AddCircle.coe_add, show (↑(k : ℝ) : UnitAddCircle) = 0 from
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨k, by simp⟩, add_zero]; rfl

private lemma π_eq {a b : ℝ} : π a = π b ↔ ∃ k : ℤ, a = b + k := by
  constructor
  · intro h
    have hh : (↑(a - b) : UnitAddCircle) = 0 := by rw [AddCircle.coe_sub, sub_eq_zero]; exact h
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hh
    rw [zsmul_eq_mul, mul_one] at hk; exact ⟨k, by linarith⟩
  · rintro ⟨k, rfl⟩; exact π_shift b k

private lemma shift_one (F : RealLift f) (r : ℝ) : F.val (r + 1) = F.val r + circleMapDegree f := by
  let A (t : ℝ) := F.val (t + 1)
  let B (t : ℝ) := F.val t + circleMapDegree f
  have h₀ := circleMapDegree_eq_lift f F.val F.property
  have hz : A 0 = B 0 := by dsimp [A, B]; rw [zero_add]; linarith
  have eq : π ∘ A = π ∘ B := by
    funext t; change π (F.val (t + 1)) = π (F.val t + circleMapDegree f)
    rw [π_shift]; change (↑(F.val (t + 1)) : UnitAddCircle) = ↑(F.val t)
    rw [F.property, F.property]; congr 1; simp
  exact congrFun ((AddCircle.isCoveringMap_coe (1 : ℝ)).eq_of_comp_eq
    (by dsimp [A]; fun_prop) (by dsimp [B]; fun_prop) eq 0 hz) r

private lemma shift (F : RealLift f) (a : ℝ) (n : ℤ) :
    F.val (a + n) = F.val a + n * (circleMapDegree f : ℝ) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => push_cast at ih ⊢; rw [← add_assoc, shift_one, ih]; ring
  | pred n ih =>
    push_cast at ih ⊢; have he := shift_one f F (a + (-(n : ℝ)) - 1)
    rw [sub_add_cancel, ih] at he; rw [← add_sub_assoc]; linarith

public abbrev Coin := {x : UnitAddCircle // f x = g x}

/-- **The path relation between coincidences of two circle maps.**

Let $f$ and $g$ be continuous self-maps of the period-one circle. Two coincidence points $x,y$,
where the maps agree, are Nielsen equivalent when there is a path from $x$ to $y$ whose images by
$f$ and $g$ are homotopic with both endpoints fixed. The path between $x$ and $y$ need not
consist of coincidence points.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.1, pp. 26–30, for path homotopy and circle winding. The coincidence
relation is used here with both endpoints fixed. -/
public def Nielsen (x y : Coin f g) : Prop := ∃ c : Path x.val y.val,
  (c.map f.continuous).Homotopic ((c.map g.continuous).cast x.property y.property)

private lemma path_test {x y : UnitAddCircle} (A B : Path x y) (u v : C(I, ℝ))
    (hu : π ∘ u = A) (hv : π ∘ v = B) (hs : u 0 = v 0) : A.Homotopic B ↔ u 1 = v 1 := by
  let h := AddCircle.isCoveringMap_coe (1 : ℝ)
  let e : π ⁻¹' {x} := ⟨u 0, (congrFun hu 0).trans A.source⟩
  constructor
  · intro hh
    have ha := h.monodromy_eq_apply_one (e := e) (Γ := u) hu rfl
    have hb := h.monodromy_eq_apply_one (e := e) (Γ := v) hv hs.symm
    exact ha.symm.trans ((congrArg (fun q : Path.Homotopic.Quotient x y ↦ (h.monodromy q e).val)
      (Path.Homotopic.Quotient.eq.mpr hh)).trans hb)
  · intro ht
    let a : Path (u 0) (u 1) := ⟨u, rfl, rfl⟩
    let b : Path (u 0) (u 1) := ⟨v, hs.symm, ht.symm⟩
    have hh := (SimplyConnectedSpace.paths_homotopic a b).map π
    have hx := ((congrFun hu 0).trans A.source).symm
    have hy := ((congrFun hu 1).trans A.target).symm
    have ea : (a.map π.continuous).cast hx hy = A := Path.ext hu
    have eb : (b.map π.continuous).cast hx hy = B := Path.ext hv
    rw [← ea, ← eb]; exact hh.pathCast hx hy

public abbrev Residues := ℤ ⧸ AddSubgroup.zmultiples (circleMapDegree f - circleMapDegree g)

variable {f g} (F : RealLift f) (G : RealLift g)
private abbrev D : C(ℝ, ℝ) := F.val - G.val
private lemma dshift (a : ℝ) (n : ℤ) :
    D F G (a + n) = D F G a + n * ((circleMapDegree f - circleMapDegree g : ℤ) : ℝ) := by
  change F.val _ - G.val _ = F.val _ - G.val _ + _; rw [shift, shift]; push_cast; ring

private lemma nielsen_lifts (x y : Coin f g) (a b : ℝ) (hx : π a = x.val) (hy : π b = y.val) :
    Nielsen f g x y ↔ ∃ n : ℤ, D F G (b + n) = D F G a := by
  obtain ⟨k, hk⟩ := π_eq.mp ((F.property a).trans
    (((congrArg f hx).trans (x.property.trans (congrArg g hx).symm)).trans (G.property a).symm))
  have key (c : Path x.val y.val) (l : C(I, ℝ)) (hl : π ∘ l = c) (ha : l 0 = a) :
      (c.map f.continuous).Homotopic ((c.map g.continuous).cast x.property y.property) ↔
        D F G (l 1) = D F G a := by
    let v : C(I, ℝ) := ⟨fun t ↦ G.val (l t) + k, by fun_prop⟩
    have h₁ : π ∘ (F.val.comp l) = c.map f.continuous :=
      funext fun t ↦ (F.property _).trans (congrArg f (congrFun hl t))
    have h₂ : π ∘ v = (c.map g.continuous).cast x.property y.property :=
      funext fun t ↦ (π_shift _ _).trans ((G.property _).trans (congrArg g (congrFun hl t)))
    rw [path_test _ _ _ _ h₁ h₂ (by change F.val (l 0) = G.val (l 0) + k; rw [ha, hk])]
    change F.val _ = G.val _ + k ↔ F.val _ - G.val _ = F.val a - G.val a
    rw [hk]; constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨c, hc⟩
    let h := AddCircle.isCoveringMap_coe (1 : ℝ)
    let l := h.liftPath c.toContinuousMap a (c.source.trans hx.symm)
    have hl := h.liftPath_lifts c.toContinuousMap a (c.source.trans hx.symm)
    obtain ⟨n, hn⟩ := π_eq.mp ((congrFun hl 1).trans (c.target.trans hy.symm))
    exact ⟨n, hn ▸ (key c l hl (h.liftPath_zero ..)).mp hc⟩
  · rintro ⟨n, hn⟩
    let l := PathConnectedSpace.somePath a (b + n)
    let c := (l.map π.continuous).cast hx.symm ((π_shift b n).trans hy).symm
    refine ⟨c, (key c l.toContinuousMap rfl l.source).mpr ?_⟩
    change D F G (l 1) = _; rw [l.target]; exact hn

private def rep (x : UnitAddCircle) : ℝ := (AddCircle.equivIco 1 0 x).val
private lemma rep_eq (x : UnitAddCircle) : π (rep x) = x := AddCircle.coe_equivIco ..
private lemma displacement_int (x : Coin f g) : ∃ z : ℤ, D F G (rep x.val) = (z : ℝ) := by
  have e : f (π (rep x.val)) = g (π (rep x.val)) := by rw [rep_eq]; exact x.property
  obtain ⟨z, hz⟩ := π_eq.mp ((F.property _).trans (e.trans (G.property _).symm))
  exact ⟨z, by change F.val _ - G.val _ = _; linarith⟩
private def offset (x : Coin f g) := (displacement_int F G x).choose
private lemma offset_eq (x : Coin f g) : D F G (rep x.val) = (offset F G x : ℝ) :=
  (displacement_int F G x).choose_spec

/-- **The displacement label of a circle coincidence point.**

Fix continuous circle maps $f,g$ of winding degrees $d,e$ and real lifts $F,G$ of their
composites with $\mathbb R\to\mathbb R/\mathbb Z$. At a coincidence $x$, the difference
$F(a)-G(a)$ is an integer for any representative $a$ of $x$. Its class modulo $(d-e)\mathbb Z$ is
independent of that representative. The pair of real lifts is held fixed.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.1, Theorem 1.7 and its proof, printed pp. 29–30, for integer lift
displacements. The residue labeling for a pair of maps is derived here. -/
public def label (x : Coin f g) : Residues f g := QuotientAddGroup.mk (offset F G x)

public theorem label_formula (x : Coin f g) (a : ℝ) (z : ℤ) (ha : (a : UnitAddCircle) = x.val)
    (hz : F.val a - G.val a = z) : label F G x = QuotientAddGroup.mk z := by
  obtain ⟨n, hn⟩ := π_eq.mp ((rep_eq x.val).trans ha.symm)
  have h := offset_eq F G x; rw [hn, dshift, show D F G a = z from hz] at h
  apply QuotientAddGroup.eq_iff_sub_mem.mpr; refine ⟨n, ?_⟩
  change n • (circleMapDegree f - circleMapDegree g) = _; rw [zsmul_eq_mul]
  apply Int.cast_injective (α := ℝ); push_cast at *; linarith

/- Changing either real lift relabels all coincidences by the same integer translation. -/
public def translateLift {h : C(UnitAddCircle, UnitAddCircle)} (H : RealLift h) (k : ℤ) :
    RealLift h := ⟨⟨fun t ↦ H.val t + k, by fun_prop⟩,
      fun t ↦ (π_shift (H.val t) k).trans (H.property t)⟩

public theorem label_translate (k l : ℤ) (x : Coin f g) :
    label (translateLift F k) (translateLift G l) x =
      label F G x + QuotientAddGroup.mk (k - l) := by
  let a := rep x.val
  have ho : F.val a - G.val a = (offset F G x : ℝ) := offset_eq F G x
  have hz : (translateLift F k).val a - (translateLift G l).val a =
      ((offset F G x + (k - l) : ℤ) : ℝ) := by
    change F.val a + k - (G.val a + l) = _; push_cast; linarith
  exact (label_formula _ _ x a _ (rep_eq _) hz).trans ((QuotientAddGroup.mk' _).map_add _ _)

/-- **Circle coincidence points are Nielsen equivalent exactly when their labels agree.**

For two continuous circle maps of winding degrees $d,e$, fix a real lift of each map. Two
coincidences are joined by a path whose two image paths are homotopic relative to their endpoints
if and only if the integer differences of the chosen lifts agree modulo $(d-e)\mathbb Z$. This
comparison also holds when $d=e$, in which case it is equality of integers.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.1, Theorem 1.7 and its proof, pp. 29–30, and §1.3, Proposition 1.30,
p. 60, for path winding and covering path lifting. The circle coincidence classification is
derived here. -/
public theorem nielsen_iff (x y : Coin f g) : Nielsen f g x y ↔ label F G x = label F G y := by
  rw [nielsen_lifts F G x y _ _ (rep_eq x.val) (rep_eq y.val)]
  change _ ↔ (QuotientAddGroup.mk (offset F G x) : Residues f g) =
    QuotientAddGroup.mk (offset F G y)
  rw [QuotientAddGroup.eq_iff_sub_mem]; constructor
  · rintro ⟨n, hn⟩; rw [dshift, offset_eq, offset_eq] at hn; refine ⟨n, ?_⟩
    change n • (circleMapDegree f - circleMapDegree g) = _; rw [zsmul_eq_mul]
    apply Int.cast_injective (α := ℝ); push_cast at *; linarith
  · rintro ⟨n, hn⟩; refine ⟨n, ?_⟩; rw [dshift, offset_eq, offset_eq]
    change n • (circleMapDegree f - circleMapDegree g) = _ at hn; rw [zsmul_eq_mul] at hn
    have he := congrArg (Int.cast : ℤ → ℝ) hn; push_cast at he ⊢; linarith

private lemma donto (hd : circleMapDegree f - circleMapDegree g ≠ 0) : Surjective (D F G) := by
  intro y
  let d := circleMapDegree f - circleMapDegree g
  let c := D F G 0
  obtain ⟨N, hN⟩ := exists_nat_gt |y - c|
  have hb : (1 : ℝ) ≤ |(d : ℝ)| := by exact_mod_cast Int.one_le_abs hd
  have h₁ : D F G ((N : ℤ) : ℝ) = c + N * (d : ℝ) := by
    simpa only [zero_add, Int.cast_natCast, c, d] using dshift F G 0 (N : ℤ)
  have h₂ : D F G ((-(N : ℤ)) : ℝ) = c - N * (d : ℝ) := by
    simpa only [zero_add, Int.cast_natCast, Int.cast_neg, neg_mul, sub_eq_add_neg, c, d]
      using dshift F G 0 (-(N : ℤ))
  have hY := abs_lt.mp hN
  have hmem : y ∈ uIcc (D F G ((N : ℤ) : ℝ)) (D F G ((-(N : ℤ)) : ℝ)) := by
    rw [h₁, h₂, Set.mem_uIcc]; rcases le_total 0 (d : ℝ) with h | h
    · rw [abs_of_nonneg h] at hb; right; constructor <;>
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (sub_nonneg.mpr hb)]
    · rw [abs_of_nonpos h] at hb; left; constructor <;>
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (sub_nonneg.mpr hb)]
  obtain ⟨x, _, he⟩ := intermediate_value_uIcc (D F G).continuous.continuousOn hmem; exact ⟨x, he⟩

public theorem label_surjective (hd : circleMapDegree f ≠ circleMapDegree g) :
    Surjective (label F G) := by
  rintro ⟨z⟩; obtain ⟨a, ha⟩ := donto F G (sub_ne_zero.mpr hd) (z : ℝ)
  have hx : f (π a) = g (π a) := by
    change f (a : UnitAddCircle) = g (a : UnitAddCircle)
    rw [← F.property, ← G.property]; apply π_eq.mpr
    exact ⟨z, by change F.val a - G.val a = (z : ℝ) at ha; linarith⟩
  exact ⟨⟨π a, hx⟩, label_formula F G _ _ _ rfl ha⟩

variable (f g)

public def classes : Setoid (Coin f g) where
  r := Nielsen f g
  iseqv := by
    have e := nielsen_iff (someLift f) (someLift g)
    exact ⟨fun x ↦ (e x x).mpr rfl, fun h ↦ (e ..).mpr ((e ..).mp h).symm,
      fun h j ↦ (e ..).mpr (((e ..).mp h).trans ((e ..).mp j))⟩

variable {f g}

/-- **Counting Nielsen coincidence classes of circle maps of unequal degrees.**

For two continuous self-maps of the period-one circle of integer winding degrees $d\ne e$, the
quotient of their coincidence points by Nielsen equivalence is in bijection with $\mathbb
Z/|d-e|\mathbb Z$. The bijection uses a choice of real lifts. This counts equivalence classes,
not necessarily all coincidence points.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.1, Theorem 1.7, pp. 29–30, for winding; §2.2, degree property (g),
pp. 134–135, for the fixed-point existence obstruction. The exact coincidence-class count is
derived here. -/
public def classEquiv (hd : circleMapDegree f ≠ circleMapDegree g) :
    Quotient (classes f g) ≃ ZMod (circleMapDegree f - circleMapDegree g).natAbs := by
  let q : Quotient (classes f g) → Residues f g :=
    Quotient.lift (label F G) (fun _ _ h ↦ (nielsen_iff F G ..).mp h)
  refine (Equiv.ofBijective q ⟨?_, ?_⟩).trans (Int.quotientZMultiplesEquivZMod _).toEquiv
  · rintro ⟨x⟩ ⟨y⟩ h; exact Quotient.sound ((nielsen_iff F G x y).mpr h)
  · intro z; obtain ⟨x, hx⟩ := label_surjective F G hd z; exact ⟨Quotient.mk _ x, hx⟩

variable (f g)

/-- **The degree difference gives a lower bound on distinct circle coincidences.**

For any continuous self-maps $f,g$ of the circle with winding degrees $d\ne e$, there are at
least $|d-e|$ distinct points at which $f$ and $g$ agree. The coincidence set need not be finite.
In particular a circle map of degree $d\ne1$ has at least $|d-1|$ fixed points.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §2.2, degree property (g), pp. 134–135, for the sphere fixed-point
existence obstruction; its Lefschetz deduction is posed as an exercise in §2.C, Exercise 2,
p. 184. The quantitative circle bound for two maps is derived here. -/
public def witnesses (hd : circleMapDegree f ≠ circleMapDegree g) :
    Fin (circleMapDegree f - circleMapDegree g).natAbs ↪ Coin f g := by
  haveI : NeZero (circleMapDegree f - circleMapDegree g).natAbs :=
    ⟨Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hd)⟩
  let e := (ZMod.finEquiv (circleMapDegree f - circleMapDegree g).natAbs).toEquiv.trans
    (Int.quotientZMultiplesEquivZMod (circleMapDegree f - circleMapDegree g)).symm.toEquiv
  exact e.toEmbedding.trans
    (Function.Embedding.ofSurjective _ (label_surjective (someLift f) (someLift g) hd))

/- Affine representatives, including a nonzero shift when the degrees agree. -/
public def affine (d : ℤ) (b : ℝ) : C(UnitAddCircle, UnitAddCircle) :=
  ⟨fun x ↦ d • x + π b, by fun_prop⟩
public theorem affine_apply (d : ℤ) (b : ℝ) (x : UnitAddCircle) :
    affine d b x = d • x + (b : UnitAddCircle) := by rfl

private def affineLift (d : ℤ) (b : ℝ) : RealLift (affine d b) :=
  ⟨⟨fun r ↦ d * r + b, by fun_prop⟩, fun r ↦ by
    change (↑((d : ℝ) * r + b) : UnitAddCircle) = d • (r : UnitAddCircle) + _
    rw [AddCircle.coe_add, ← AddCircle.coe_zsmul, zsmul_eq_mul]; rfl⟩

public theorem degree_affine (d : ℤ) (b : ℝ) : circleMapDegree (affine d b) = d := by
  apply Int.cast_injective (α := ℝ)
  rw [circleMapDegree_eq_lift _ (affineLift d b).val (affineLift d b).property]
  dsimp [affineLift]; ring

private lemma straighten (b : ℝ) : f.Homotopic (affine (circleMapDegree f) b) := by
  let F := someLift f
  let k (r : ℝ) := F.val r - ((circleMapDegree f : ℝ) * r + b)
  have per : Function.Periodic k 1 := by intro r; dsimp only [k]; rw [shift_one]; ring
  let v : C(UnitAddCircle, ℝ) := ⟨per.lift, by
    rw [← QuotientAddGroup.isOpenQuotientMap_mk.continuous_comp_iff]
    change Continuous k; dsimp [k]; fun_prop⟩
  refine ⟨{ toFun := fun z ↦ affine (circleMapDegree f) b z.2 + π ((1 - (z.1 : ℝ)) * v z.2)
            continuous_toFun := by fun_prop
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · intro x; obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
    change affine (circleMapDegree f) b (r : UnitAddCircle) + π ((1 - (0 : I).val) * k r) = _
    rw [← (affineLift (circleMapDegree f) b).property, show (0 : I).val = 0 from rfl, sub_zero,
      one_mul]
    change (↑((circleMapDegree f : ℝ) * r + b) : UnitAddCircle) + ↑(k r) = f (r : UnitAddCircle)
    rw [← AddCircle.coe_add, ← F.property]; apply congrArg (fun u : ℝ ↦ (u : UnitAddCircle))
    dsimp [k]; ring
  · intro x; change _ + π ((1 - (1 : I).val) * v x) = _; simp [π]

private lemma homotopy_degree (h : f.Homotopic g) : circleMapDegree f = circleMapDegree g := by
  obtain ⟨H⟩ := h
  have : LocallyPathConnectedSpace I := (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).locallyPathConnectedSpace
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  let A : C(I × ℝ, UnitAddCircle) := ⟨fun z ↦ H (z.1, π z.2), by fun_prop⟩
  let z : I × ℝ := (0, 0)
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (A z)
  obtain ⟨L, ⟨_, hL⟩, _⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
    A z r hr
  let slice (t : I) : C(ℝ, ℝ) := ⟨fun s ↦ L (t, s), by fun_prop⟩
  let a : RealLift f := ⟨slice 0, fun s ↦ (congrFun hL (0, s)).trans (H.apply_zero _)⟩
  let b : RealLift g := ⟨slice 1, fun s ↦ (congrFun hL (1, s)).trans (H.apply_one _)⟩
  let l (t : I) := slice t 1 - slice t 0
  have eq : π ∘ l = fun _ ↦ (0 : UnitAddCircle) := by
    funext t; change (↑(L (t, 1) - L (t, 0)) : UnitAddCircle) = 0
    rw [AddCircle.coe_sub, sub_eq_zero]
    have e : A (t, 1) = A (t, 0) := congrArg (fun x ↦ H (t, x))
      (show π 1 = π 0 from by simpa only [Int.cast_one, zero_add] using π_shift 0 1)
    exact (congrFun hL (t, 1)).trans (e.trans (congrFun hL (t, 0)).symm)
  have hh := (AddCircle.isCoveringMap_coe (1 : ℝ)).eq_of_comp_eq
    (show Continuous l by dsimp [l, slice]; fun_prop) (continuous_const (y := l 0))
    (show π ∘ l = π ∘ (fun _ ↦ l 0) from eq.trans (funext fun _ ↦ (congrFun eq 0).symm)) 0 rfl
  apply Int.cast_injective (α := ℝ)
  rw [circleMapDegree_eq_lift f a.val a.property, circleMapDegree_eq_lift g b.val b.property]
  exact (congrFun hh 1).symm

private lemma affine_coinc (d e : ℤ) (x : UnitAddCircle) :
    affine d 0 x = affine e 0 x ↔ (d - e).natAbs • x = 0 := by
  change d • x + π 0 = e • x + π 0 ↔ _
  rw [add_right_cancel_iff, ← sub_eq_zero, sub_eq_add_neg, ← sub_zsmul]; simp

public def affineLabels (d e : ℤ) (hne : d ≠ e) :
    ZMod (d - e).natAbs ≃ Coin (affine d 0) (affine e 0) := by
  let n := (d - e).natAbs
  haveI : NeZero n := ⟨Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hne)⟩
  let a (i : ZMod n) : Coin (affine d 0) (affine e 0) := ⟨ZMod.toAddCircle i, (affine_coinc ..).mpr
    (by change n • ZMod.toAddCircle i = 0
        rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero])⟩
  refine Equiv.ofBijective a ⟨fun _ _ h ↦ ZMod.toAddCircle_injective n (congrArg Subtype.val h), ?_⟩
  intro x
  obtain ⟨m, _, hm⟩ := (AddCircle.nsmul_eq_zero_iff (NeZero.pos n)).mp
    ((affine_coinc ..).mp x.property)
  refine ⟨m, Subtype.ext ?_⟩; change ZMod.toAddCircle (m : ZMod n) = _
  rw [ZMod.toAddCircle_natCast]; simpa only [mul_one] using hm

private lemma sharp : ∃ (F G : C(UnitAddCircle, UnitAddCircle)), f.Homotopic F ∧ g.Homotopic G ∧
    Finite (Coin F G) ∧ Nat.card (Coin F G) = (circleMapDegree f - circleMapDegree g).natAbs := by
  by_cases h : circleMapDegree f = circleMapDegree g
  · let F := affine (circleMapDegree f) 0; let G := affine (circleMapDegree g) (1 / 2)
    have emp : IsEmpty (Coin F G) := ⟨fun x ↦ by
      have eq := x.property
      change circleMapDegree f • x.val + π 0 = circleMapDegree g • x.val + π (1 / 2) at eq
      rw [h, add_left_cancel_iff] at eq; obtain ⟨k, hk⟩ := π_eq.mp eq
      have hk' : (-1 : ℝ) < k ∧ (k : ℝ) < 0 := by constructor <;> linarith
      have : (-1 : ℤ) < k ∧ k < 0 := by exact_mod_cast hk'
      omega⟩
    exact ⟨F, G, straighten f _, straighten g _, inferInstance, by simp [Nat.card_of_isEmpty, h]⟩
  · have : NeZero (circleMapDegree f - circleMapDegree g).natAbs :=
      ⟨Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr h)⟩
    let e := affineLabels (circleMapDegree f) (circleMapDegree g) h
    exact ⟨_, _, straighten f 0, straighten g 0, Finite.of_equiv _ e,
      (Nat.card_congr e.symm).trans (Nat.card_zmod _)⟩

/-- **The sharp minimum coincidence count in a pair of circle homotopy classes.**

For continuous self-maps $f,g$ of the circle of winding degrees $d,e$, consider pairs of maps
freely homotopic to $f,g$, respectively, with finitely many coincidence points. The least
possible number of such points is $|d-e|$. In particular, equal degrees admit coincidence-free
representatives, but do not imply that the original maps have no coincidences.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.1, Theorem 1.7, pp. 29–30, for circle winding, and §2.2, degree
property (g), pp. 134–135, for the fixed-point obstruction. The sharp homotopy minimum for
coincidences is derived here. -/
public theorem minimum : IsLeast {k : ℕ | ∃ (F G : C(UnitAddCircle, UnitAddCircle)),
    f.Homotopic F ∧ g.Homotopic G ∧ Finite (Coin F G) ∧ Nat.card (Coin F G) = k}
    (circleMapDegree f - circleMapDegree g).natAbs := by
  refine ⟨sharp f g, ?_⟩
  rintro _ ⟨F, G, hF, hG, hc, rfl⟩
  rw [homotopy_degree _ _ hF, homotopy_degree _ _ hG]
  by_cases h : circleMapDegree F = circleMapDegree G
  · simp [h]
  · simpa only [Nat.card_fin] using Nat.card_le_card_of_injective _ (witnesses F G h).injective

/-- **The winding degree bounds the number of fixed points of a circle map.**

A continuous self-map of the period-one circle with winding degree $d\ne 1$ has at least
$|d-1|$ distinct fixed points, with no finiteness or isolation hypothesis on its fixed points.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §2.2, degree property (g), printed pp. 134–135, for the existence
obstruction; its Lefschetz deduction is posed as an exercise in §2.C, Exercise 2, p. 184.
The quantitative circle bound is derived here. -/
public def fixedPointWitnesses (hd : circleMapDegree f ≠ 1) :
    Fin (circleMapDegree f - 1).natAbs ↪ Function.fixedPoints f := by
  have h : ContinuousMap.id UnitAddCircle = affine 1 0 := by
    ext x; rw [affine_apply, one_zsmul, AddCircle.coe_zero, add_zero]; rfl
  have hi : circleMapDegree (ContinuousMap.id UnitAddCircle) = 1 := h ▸ degree_affine 1 0
  have E := witnesses f (ContinuousMap.id UnitAddCircle) (fun eq ↦ hd (eq.trans hi))
  let inc : Coin f (ContinuousMap.id UnitAddCircle) ↪ Function.fixedPoints f :=
    ⟨fun z ↦ ⟨z.val, z.property⟩, fun _ _ eq ↦ Subtype.ext (congrArg Subtype.val eq)⟩
  simpa only [hi] using E.trans inc

end CircleCoincidence
