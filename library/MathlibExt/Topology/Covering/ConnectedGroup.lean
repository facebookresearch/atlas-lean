/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Covering.DeckTransformations
import Mathlib.Topology.Homotopy.Product
import MathlibExt.Topology.Covering.LiftingCriterion
import MathlibExt.AlgebraicTopology.FundamentalGroupoid.PathTransportNaturality
import MathlibExt.AlgebraicTopology.FundamentalGroupoid.PiOneMapComposition
import MathlibExt.Topology.Covering.BasedIsomorphism
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Group.Ext
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# Group structures on connected coverings of topological groups

A lift of the identity determines the law on the total space. No assumption of simple
connectivity of the total space or of finite sheet number is needed.

## References

O. Mucuk and T. Şahan, *Coverings and crossed modules of topological groups with operations*,
[arXiv:1601.07094v1](https://arxiv.org/pdf/1601.07094v1), Theorem 2.3, p. 4.
S. A. Grigorian and R. N. Gumerov, *On the structure of finite-sheeted coverings of compact
connected groups*, [arXiv:math/0403329v1](https://arxiv.org/pdf/math/0403329v1), §3, p. 12,
classical covering group theorem recalled before Theorem 1.
-/

public noncomputable section
open Function Set Topology FundamentalGroup
namespace ConnectedCoverGroup

-- Split a loop in a product into the two axes, in categorical multiplication order.
private abbrev leftAxis {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] (b : B) :
    C(A, A × B) :=
  ⟨fun a ↦ (a, b), continuous_id.prodMk continuous_const⟩
private abbrev rightAxis {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] (a : A) :
    C(B, A × B) :=
  ⟨fun b ↦ (a, b), continuous_const.prodMk continuous_id⟩
private lemma axis_split {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] (a : A) (b : B)
    (g : FundamentalGroup (A × B) (a, b)) :
    g = map (rightAxis a) b (map .snd (a, b) g) * map (leftAxis b) a (map .fst (a, b) g) := by
  let u := Path.Homotopic.projLeft g.asHom
  let v := Path.Homotopic.projRight g.asHom
  have h₁ : (map (leftAxis b) a (map .fst (a, b) g)).asHom =
      Path.Homotopic.prod u (.refl b) := by
    change u.map (leftAxis b) = _; induction u using Path.Homotopic.Quotient.ind with
    | mk P => rfl
  have h₂ : (map (rightAxis a) b (map .snd (a, b) g)).asHom =
      Path.Homotopic.prod (.refl a) v := by
    change v.map (rightAxis a) = _; induction v using Path.Homotopic.Quotient.ind with
    | mk P => rfl
  apply CategoryTheory.End.ext
  rw [FundamentalGroup.mul_def]; change g.asHom = Path.Homotopic.Quotient.trans _ _
  rw [h₁, h₂, Path.Homotopic.comp_prod_eq_prod_comp, Path.Homotopic.Quotient.trans_refl,
    Path.Homotopic.Quotient.refl_trans, Path.Homotopic.prod_projLeft_projRight]

private lemma map_comp_apply {A B C' : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C'] (f : C(A, B)) (g : C(B, C')) {a : A} {b : B} {c : C'}
    (hf : f a = b) (hg : g b = c) (z : FundamentalGroup A a) :
    mapOfEq g hg (mapOfEq f hf z) = mapOfEq (g.comp f) ((congrArg g hf).trans hg) z :=
  (DFunLike.congr_fun (mapOfEq_comp f g hf hg ((congrArg g hf).trans hg)) z).symm

-- g acts on the two axes by maps which can already be lifted.
private lemma product_range {A B Y Z : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace Y] [TopologicalSpace Z] (p : C(Y, Z)) (F : C(A × B, Z)) (a : A) (b : B)
    (e : Y) (he : p e = F (a, b)) (L : C(A, Y)) (R : C(B, Y)) (hl : L a = e) (hr : R b = e)
    (hL : ∀ t, F (t, b) = p (L t)) (hR : ∀ t, F (a, t) = p (R t)) :
    (map F (a, b)).range ≤ (mapOfEq p he).range := by
  rintro _ ⟨g, rfl⟩
  let u : FundamentalGroup A a := map (.fst : C(A × B, A)) (a, b) g
  let v : FundamentalGroup B b := map (.snd : C(A × B, B)) (a, b) g
  refine ⟨mapOfEq R hr v * mapOfEq L hl u, ?_⟩
  have left : map F (a, b) (map (leftAxis b) a u) = mapOfEq p he (mapOfEq L hl u) := by
    rw [← mapOfEq_rfl F (a, b), ← mapOfEq_rfl (leftAxis b) a, map_comp_apply, map_comp_apply]
    exact DFunLike.congr_fun (mapOfEq_congr (ContinuousMap.ext hL) _ _) u
  have right : map F (a, b) (map (rightAxis a) b v) = mapOfEq p he (mapOfEq R hr v) := by
    rw [← mapOfEq_rfl F (a, b), ← mapOfEq_rfl (rightAxis a) b, map_comp_apply, map_comp_apply]
    exact DFunLike.congr_fun (mapOfEq_congr (ContinuousMap.ext hR) _ _) v
  conv_rhs => rw [axis_split a b g, map_mul]
  rw [map_mul, ← left, ← right]

variable {E G : Type*} [TopologicalSpace E] [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [PathConnectedSpace E] [LocallyPathConnectedSpace E] {p : E → G}
variable (hp : IsCoveringMap p) (e : E) (he : p e = 1)
private def baseMul : C(E × E, G) := ⟨fun z ↦ p z.1 * p z.2,
  (hp.continuous.comp continuous_fst).mul (hp.continuous.comp continuous_snd)⟩
include he in
private lemma lift_mul_exists : ∃ m : C(E × E, E), m (e, e) = e ∧ p ∘ m = baseMul hp := by
  let f : C(E, G) := ⟨p, hp.continuous⟩
  have h : p e = baseMul hp (e, e) := by change p e = p e * p e; rw [he, one_mul]
  exact (hp.existsUnique_continuousMap_lifts_of_range_le h
    (product_range f (baseMul hp) e e e h (.id E) (.id E) rfl rfl
      (fun t ↦ by change p t * p e = p t; rw [he, mul_one])
      (fun t ↦ by change p e * p t = p t; rw [he, one_mul]))).exists

-- Once the multiplication has lifted, inverse points can be found by lifting
-- the inverse of a path downstairs. No inverse operation on the source is presumed.
omit [LocallyPathConnectedSpace E] in
include hp he in
private lemma complete_law (m : C(E × E, E)) (hm : m (e, e) = e)
    (hmap : ∀ a b, p (m (a, b)) = p a * p b) :
    ∃ L : Group E, letI := L
      (1 : E) = e ∧ IsTopologicalGroup E ∧ ∀ a b : E, p (a * b) = p a * p b := by
  have unitL : ∀ a, m (e, a) = a := congrFun (hp.eq_of_comp_eq
    (m.continuous.comp (continuous_const.prodMk continuous_id)) continuous_id
    (funext fun a ↦ by change p (m (e, a)) = p a; rw [hmap, he, one_mul]) e hm)
  have assoc : ∀ a b c, m (m (a, b), c) = m (a, m (b, c)) := by
    have h := hp.eq_of_comp_eq (g₁ := fun z : E × E × E ↦ m (m (z.1, z.2.1), z.2.2))
      (g₂ := fun z ↦ m (z.1, m z.2)) (by fun_prop) (by fun_prop)
      (funext fun z ↦ by simp only [Function.comp_apply, hmap, mul_assoc])
      (e, e, e) (by simp only [hm])
    exact fun a b c ↦ congrFun h (a, b, c)
  have existInv (a : E) : ∃ b, m (b, a) = e := by
    let η := PathConnectedSpace.somePath e a
    let v : C(unitInterval, G) := ⟨fun t ↦ (p (η t))⁻¹, (hp.continuous.comp η.continuous).inv⟩
    obtain ⟨w, hw, hw₀⟩ := hp.exists_path_lifts v e (by change (p (η 0))⁻¹ = p e; simp [η, he])
    have hc (t : unitInterval) : p (m (w t, η t)) = 1 := by
      rw [hmap, show p (w t) = (p (η t))⁻¹ from congrFun hw t, inv_mul_cancel]
    refine ⟨w 1, ?_⟩
    have h := hp.const_of_comp (m.continuous.comp (w.continuous.prodMk η.continuous))
      (fun t u ↦ (hc t).trans (hc u).symm) 1 0
    simpa only [Function.comp_apply, hw₀, η.source, η.target, hm] using h
  let _ : One E := ⟨e⟩
  let _ : Mul E := ⟨fun a b ↦ m (a, b)⟩
  let _ : Inv E := ⟨fun a ↦ (existInv a).choose⟩
  let L := Group.ofLeftAxioms (G := E) assoc unitL (fun a ↦ (existInv a).choose_spec)
  let _ := L
  have one' : p (1 : E) = 1 := he
  let P : E →* G := ⟨⟨p, one'⟩, hmap⟩
  have cm : ContinuousMul E := ⟨m.continuous⟩
  refine ⟨L, rfl, { continuous_mul := m.continuous, continuous_inv := ?_ }, hmap⟩
  -- Near x choose the sheet at x⁻¹. The product of the local inverse candidate
  -- with x stays in the identity sheet and projects to 1, hence equals 1.
  apply continuous_iff_continuousAt.mpr; intro x
  obtain ⟨c, hx, eq⟩ := hp.isLocalHomeomorph x⁻¹
  have base (y : E) : p y⁻¹ = (p y)⁻¹ := P.map_inv y
  let b (y : E) := (p y)⁻¹
  have cb : Continuous b := hp.continuous.inv
  have inT : b x ∈ c.target := by
    change (p x)⁻¹ ∈ _; rw [← base, eq]; exact c.map_source hx
  let g (y : E) := c.symm (b y)
  have cg : ContinuousAt g x := (c.continuousAt_symm inT).comp cb.continuousAt
  have gx : g x = x⁻¹ := by change c.symm ((p x)⁻¹) = _; rw [← base, eq, c.left_inv hx]
  obtain ⟨U, hU, h₁, hinj⟩ := hp.isLocalHomeomorph.isLocallyInjective (1 : E)
  have hprod : ∀ᶠ y in 𝓝 x, g y * y ∈ U := (cg.mul continuousAt_id).preimage_mem_nhds
    (hU.mem_nhds (by change g x * x ∈ U; rw [gx, inv_mul_cancel]; exact h₁))
  have same : (fun y : E ↦ y⁻¹) =ᶠ[𝓝 x] g := by
    filter_upwards [cb.continuousAt.preimage_mem_nhds (c.open_target.mem_nhds inT), hprod]
      with y hy hyU
    have py : p (g y) = (p y)⁻¹ := by change p (c.symm (b y)) = b y; rw [eq, c.right_inv hy]
    have hmul : g y * y = 1 := hinj hyU h₁ (by
      change p (m (g y, y)) = p (1 : E); rw [hmap, py, inv_mul_cancel, one'])
    exact (eq_inv_of_mul_eq_one_left hmul).symm
  exact cg.congr_of_eventuallyEq same

include hp he in
/-- **A pointed connected covering of a topological group carries a unique group law.**
Let $p:E\to G$ be a covering of a topological group with path-connected, locally
path-connected total space, and fix $e$ over the identity. There is exactly one group
structure on $E$ making its given topology a group topology, with identity $e$ and
$p$ multiplicative. The total space need not be simply connected.

Source: O. Mucuk and T. Şahan, [*Coverings and crossed modules of topological groups
with operations*](https://arxiv.org/pdf/1601.07094v1), Theorem 2.3, p. 4, for connected
coverings of a connected, locally path-connected, semilocally simply connected group.
S. A. Grigorian and R. N. Gumerov, [*On the structure of finite-sheeted coverings of
compact connected groups*](https://arxiv.org/pdf/math/0403329v1), §3, p. 12, recall the
classical uniqueness theorem for a locally path-connected base. Requiring local path
connectedness on the total space instead is the formulation derived here. -/
theorem existsUnique_law : ∃! L : Group E, letI := L
    (1 : E) = e ∧ IsTopologicalGroup E ∧ ∀ a b : E, p (a * b) = p a * p b := by
  obtain ⟨m, hm, hM⟩ := lift_mul_exists hp e he
  have hmap (a b : E) : p (m (a, b)) = p a * p b := congrFun hM (a, b)
  obtain ⟨L, hL⟩ := complete_law hp e he m hm hmap
  refine ⟨L, hL, ?_⟩
  intro K hK
  let opL : E × E → E := fun z ↦ @Mul.mul E L.toMul z.1 z.2
  let opK : E × E → E := fun z ↦ @Mul.mul E K.toMul z.1 z.2
  have cL : Continuous opL := hL.2.1.continuous_mul
  have cK : Continuous opK := hK.2.1.continuous_mul
  have atK : opK (e, e) = e := by let _ := K; change e * e = e; rw [← hK.1, one_mul]
  have atL : opL (e, e) = e := by let _ := L; change e * e = e; rw [← hL.1, one_mul]
  have eq := hp.eq_of_comp_eq cK cL (funext fun z ↦ (hK.2.2 z.1 z.2).trans (hL.2.2 _ _).symm)
    (e, e) (atK.trans atL.symm)
  apply Group.ext; funext a b; exact congrFun eq (a, b)

-- Expose the unique law without adding a global instance; changing the chosen
-- identity changes the multiplication on the same underlying space.
@[instance_reducible] def law : Group E := (existsUnique_law hp e he).exists.choose

theorem law_spec : letI := law hp e he
    (1 : E) = e ∧ IsTopologicalGroup E ∧ ∀ a b : E, p (a * b) = p a * p b :=
  (existsUnique_law hp e he).exists.choose_spec

/-- **The covering group theorem over a locally path-connected group.** Let $p:E\to G$
be a covering from a connected space to a locally path-connected
topological group. For each point over the identity there is exactly one group law
with that identity making $E$ a topological group and $p$ a homomorphism. No covering
of $E$ by a simply connected space is specified as part of the data.

Source: O. Mucuk and T. Şahan, [*Coverings and crossed modules of topological groups
with operations*](https://arxiv.org/pdf/1601.07094v1), Theorem 2.3, p. 4, in the
semilocally simply connected setting. S. A. Grigorian and R. N. Gumerov,
[*On the structure of finite-sheeted coverings of compact connected
groups*](https://arxiv.org/pdf/math/0403329v1),
§3, p. 12, recall the classical path-connected-cover version without that hypothesis.
The formulation without a surjectivity assumption is derived here. -/
theorem covering_group_theorem {D : Type*} [TopologicalSpace D] [ConnectedSpace D]
    [LocallyPathConnectedSpace G] {π : D → G} (hπ : IsCoveringMap π)
    (d : D) (hd : π d = 1) : ∃! L : Group D, letI := L
      (1 : D) = d ∧ IsTopologicalGroup D ∧ ∀ a b : D, π (a * b) = π a * π b := by
  have := hπ.locallyPathConnectedSpace
  have : PathConnectedSpace D := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  exact existsUnique_law hπ d hd

section Homomorphism
variable {H K : Type*} [TopologicalSpace H] [TopologicalSpace K] [Group H] [Group K]
    [IsTopologicalGroup H] [PreconnectedSpace H]
    (P : H →* K) (hP : IsCoveringMap P)

include hP in
/-- **The discrete central kernel of a connected covering homomorphism.** If a
homomorphism of topological groups is a covering map and its domain is connected,
its kernel has discrete subspace topology and each kernel element commutes with
all elements of the domain. The ambient group need not be abelian.

Source: Posed in J. P. May, [*A Concise Course in
Algebraic Topology*](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf),
Chapter 3, Problems 2(a)–(b), p. 32, for connected, locally path-connected group covers.
The preconnected-domain version is derived here. -/
theorem discrete_central : DiscreteTopology P.ker ∧ P.ker ≤ Subgroup.center H := by
  refine ⟨(hP 1).discreteTopology_fiber, ?_⟩
  intro k hk; apply Subgroup.mem_center_iff.mpr
  have h : P k = 1 := hk
  exact congrFun (hP.eq_of_comp_eq (g₁ := fun x : H ↦ x * k) (g₂ := fun x ↦ k * x)
    (by fun_prop) (by fun_prop) (funext fun x ↦ by simp [Function.comp_apply, map_mul, h]) 1
    (by simp))

private def translateHom : P.ker →* deck P where
  toFun k := ⟨Homeomorph.mulLeft k.val, funext fun x ↦ by
    change P (k.val * x) = P x; rw [map_mul, show P k.val = 1 from k.2, one_mul]⟩
  map_one' := Subtype.ext (Homeomorph.ext fun x ↦ one_mul x)
  map_mul' a b := Subtype.ext (Homeomorph.ext fun x ↦ mul_assoc a.val b.val x)

/-- **Deck transformations are exactly the kernel translations.** For a covering
homomorphism $P:H\to K$ with connected domain, the kernel is isomorphic to the deck
group of the covering by $k\mapsto(x\mapsto kx)$. The inverse evaluates a deck map
at the identity. In particular the deck group need not be computed by choosing paths.

Source: J. P. May, [*A Concise Course in
Algebraic Topology*](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf),
Chapter 3, Problem 2(c), p. 32, poses the kernel translation isomorphism for connected,
locally path-connected group covers. The preconnected case is derived here. -/
def kernelDeck : P.ker ≃* deck P := MulEquiv.ofBijective (translateHom P) (by
  constructor
  · intro a b h; apply Subtype.ext; have eq := congrArg (fun g : deck P ↦ g • (1 : H)) h
    change a.val * 1 = b.val * 1 at eq; simpa only [mul_one] using eq
  · intro g
    let k : P.ker := ⟨g • (1 : H), (deck.proj_smul g _).trans P.map_one⟩
    exact ⟨k, hP.deck_eq_of_smul_eq (e := (1 : H)) (mul_one _)⟩)

theorem kernelDeck_apply (k : P.ker) (x : H) : kernelDeck P hP k • x = k.val * x := by rfl

theorem kernelDeck_symm (g : deck P) : ((kernelDeck P hP).symm g).val = g • (1 : H) := by
  let φ := kernelDeck P hP
  calc
    _ = ((φ.symm g).val * 1) := (mul_one _).symm
    _ = φ (φ.symm g) • (1 : H) := (kernelDeck_apply ..).symm
    _ = _ := by rw [φ.apply_symm_apply]

include hP in
/-- **Commutativity ascends a connected group cover.** If $P:H\to K$ is a covering
homomorphism with connected domain and $K$ is abelian, then $H$ is abelian too.

Source: S. A. Grigorian and R. N. Gumerov, [*On the structure of finite-sheeted
coverings of compact connected groups*](https://arxiv.org/pdf/math/0403329v1), §3,
p. 12, classical covering group theorem, for a path-connected cover of a connected,
locally path-connected group. The version for a preconnected domain with no local
hypotheses, applied to the given group law, is derived here. -/
theorem commutative_of_base [IsMulCommutative K] : IsMulCommutative H := by
  apply isMulCommutative_iff.mpr; intro a b
  have h := hP.eq_of_comp_eq (g₁ := fun z : H × H ↦ z.1 * z.2) (g₂ := fun z ↦ z.2 * z.1)
    (by fun_prop) (by fun_prop) (funext fun z ↦ by simp [Function.comp_apply, mul_comm' (P z.1)])
    (1, 1) rfl
  exact congrFun h (a, b)

omit [IsTopologicalGroup G] in
/-- **A pointed lift of a homomorphism is multiplicative.** Let $q:K\to G$ be a group homomorphism
which is a covering map, with continuous multiplication on $K$. Any continuous lift to $K$ of a
homomorphism from a connected topological group $H$ to $G$ preserves multiplication if it sends
identity to identity.

Source: This functoriality is derived here for the covering group theorem of O. Mucuk
and T. Şahan, [*Coverings and crossed modules of topological groups with
operations*](https://arxiv.org/pdf/1601.07094v1),
Theorem 2.3, p. 4. -/
theorem pointed_lift_mul [ContinuousMul K] (Q : K →* G) (hQ : IsCoveringMap Q) (f : H →* G)
    (F : C(H, K)) (h₁ : F 1 = 1) (hf : ∀ x, Q (F x) = f x) (a b : H) : F (a * b) = F a * F b := by
  have eq := hQ.eq_of_comp_eq (g₁ := fun z : H × H ↦ F (z.1 * z.2)) (g₂ := fun z ↦ F z.1 * F z.2)
    (by fun_prop) (by fun_prop) (funext fun z ↦ by simp [Function.comp_apply, hf])
    (1, 1) (by simp [h₁])
  exact congrFun eq (a, b)

end Homomorphism

section ChangeOfIdentity
variable {H K : Type*} [TopologicalSpace H] [Group H] [IsTopologicalGroup H]
    [PathConnectedSpace H] [LocallyPathConnectedSpace H]
    [TopologicalSpace K] [Group K] [IsTopologicalGroup K]
    (P : H →* K) (hP : IsCoveringMap P) (k : P.ker)

/-- **Changing the identity sheet changes the multiplication.** Let $H$ be a path-connected,
locally path-connected topological group whose covering map to $K$ is a homomorphism, and let $k$
belong to its kernel. If the new identity is chosen
to be $k$, the new product on the same total space is $(a,b)\mapsto a k^{-1} b$ and
the new inverse of $a$ is $k a^{-1} k$. All products on the right use the original law.

Source: These change-of-mark formulas are derived here from the choice of identity in
O. Mucuk and T. Şahan, [*Coverings and crossed modules of topological groups with
operations*](https://arxiv.org/pdf/1601.07094v1), Theorem 2.3, p. 4. -/
theorem change_identity (a b : H) :
    @Mul.mul H (law hP k.val k.property).toMul a b = a * k.val⁻¹ * b ∧
      @Inv.inv H (law hP k.val k.property).toInv a = k.val * a⁻¹ * k.val := by
  let mul' (x y : H) := @Mul.mul H (law hP k.val k.property).toMul x y
  have spec := law_spec hP k.val k.property
  have cm : Continuous (fun z : H × H ↦ mul' z.1 z.2) := spec.2.1.continuous_mul
  have hk : P k.val = 1 := k.property
  have old : ∀ a b : H, mul' a b = a * k.val⁻¹ * b := by
    have h := hP.eq_of_comp_eq cm (g₂ := fun z : H × H ↦ z.1 * k.val⁻¹ * z.2) (by fun_prop)
      (funext fun z ↦ (spec.2.2 z.1 z.2).trans (by simp [hk])) (k.val, k.val) (by
        change mul' k.val k.val = k.val * k.val⁻¹ * k.val
        have atK : mul' k.val k.val = k.val := by
          let _ := law hP k.val k.property
          change (k : H) * (k : H) = k.val; rw [← spec.1, one_mul]
        rw [atK, mul_inv_cancel, one_mul])
    exact fun a b ↦ congrFun h (a, b)
  refine ⟨old a b, ?_⟩
  let j := @Inv.inv H (law hP k.val k.property).toInv a
  have eq : mul' j a = k.val := (@inv_mul_cancel H (law hP k.val k.property) a).trans spec.1
  rw [old] at eq
  have h := eq_mul_inv_iff_mul_eq.mpr eq
  have h' : j = (k.val * a⁻¹) * (k.val⁻¹)⁻¹ := eq_mul_inv_iff_mul_eq.mpr h
  simpa only [inv_inv] using h'
end ChangeOfIdentity

section LiftingHom
variable {H K D : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [PathConnectedSpace H] [LocallyPathConnectedSpace H]
    [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [Group D] [TopologicalSpace D]

/-- **Recognition of lifts that are homomorphisms.** A continuous homomorphism from a
path-connected, locally path-connected topological group lifts to a continuous
homomorphism through a covering homomorphism exactly when its induced subgroup of the
fundamental group at the identity is contained in the subgroup of the covering. In
that case the lift is unique, not just unique up to homotopy.

Source: The covering-space lifting criterion is A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, Proposition 1.33, p. 61. This homomorphism version is derived here. -/
theorem existsUnique_hom_iff (Q : K →* D) (hQ : IsCoveringMap Q) (f : H →* D) (hf : Continuous f) :
    (∃! F : ContinuousMonoidHom H K, ∀ x, Q (F x) = f x) ↔
      (map (⟨f, hf⟩ : C(H, D)) 1).range ≤
        (mapOfEq (⟨Q, hQ.continuous⟩ : C(K, D)) (Q.map_one.trans f.map_one.symm)).range := by
  let t : C(H, D) := ⟨f, hf⟩
  have hbase : Q 1 = t 1 := Q.map_one.trans f.map_one.symm
  constructor
  · rintro ⟨F, hF, _⟩
    exact hQ.range_map_le_of_lift (F := F.toContinuousMap) hbase F.map_one (funext hF)
  · intro sub
    obtain ⟨L, ⟨h₁, hL⟩, hu⟩ := hQ.existsUnique_continuousMap_lifts_of_range_le (f := t) hbase sub
    let F : ContinuousMonoidHom H K := { L with
      map_one' := h₁
      map_mul' := pointed_lift_mul Q hQ f L h₁ (congrFun hL) }
    refine ⟨F, congrFun hL, fun F' h' ↦ ?_⟩
    have eq : F'.toContinuousMap = L := hu _ ⟨F'.map_one, funext h'⟩
    exact DFunLike.ext _ _ (fun x ↦ DFunLike.congr_fun eq x)
end LiftingHom
end ConnectedCoverGroup
