/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Perm.PermOrbit
public import MathlibExt.Combinatorics.Enumerative.GridReflectionTilings
import MathlibExt.Combinatorics.Enumerative.GridTilingComputations

/-!
# Fixed tilings as a product over permutation orbits

For finite cell and tile types with decidable equality, a tiling fixed by a cell permutation
and a design permutation is determined by one design per cell orbit. On an orbit of length
`k`, the representative's design must be fixed by the `k`th power of the design permutation.
This also counts singleton orbits and does not require a bound on the order of either
permutation. The formula generalizes the source's grid, cylinder and torus actions to
arbitrary permutations of the two finite types.

## References

* Peter Kagey and William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
  Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 20 (p. 12).
  <https://cs.uwaterloo.ca/journals/JIS/VOL27/Kagey/kagey6.pdf>
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Orbits of a permutation.** Let $\alpha$ be a finite set and $\varphi$ a permutation of
$\alpha$. For $c \in \alpha$ let $O(c) = \{\varphi^k(c) : k \in \mathbb{N}\}$ be the orbit of $c$
under $\varphi$. The set of orbits of $\varphi$ is the set $\{O(c) : c \in \alpha\}$ of subsets of
$\alpha$, in which each orbit occurs once.

Fixed points of $\varphi$ contribute singleton orbits, which the paper's Theorem 20 needs.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 20. -/
public noncomputable def permOrbits {α : Type*} [Fintype α] [DecidableEq α]
    (φ : Equiv.Perm α) : Finset (Finset α) := by
  classical
  exact Finset.univ.image (permOrbit φ)

end

/-- **Membership in the set of cell orbits.** For a permutation of a finite type with decidable
 equality, a finset of cells is an orbit exactly when it is the orbit of some cell. -/
public theorem mem_permOrbits_iff {α : Type*} [Fintype α] [DecidableEq α]
    {φ : Equiv.Perm α} {θ : Finset α} : θ ∈ permOrbits φ ↔ ∃ c, permOrbit φ c = θ := by
  classical
  simp [permOrbits]

private theorem permOrbit_eq_of_sameCycle {α : Type*} [Fintype α] [DecidableEq α]
    {φ : Equiv.Perm α} {a b : α} (h : φ.SameCycle a b) : permOrbit φ a = permOrbit φ b := by
  ext c
  rw [mem_permOrbit_iff_sameCycle, mem_permOrbit_iff_sameCycle]
  exact ⟨h.symm.trans, h.trans⟩

private theorem isCycleOn_permOrbit {α : Type*} [Fintype α] [DecidableEq α]
    (φ : Equiv.Perm α) (a : α) : φ.IsCycleOn (permOrbit φ a : Set α) := by
  refine ⟨φ.bijOn (fun b => ?_), fun b hb c hc => ?_⟩
  · simpa only [Finset.mem_coe, mem_permOrbit_iff_sameCycle] using
      (Equiv.Perm.sameCycle_apply_right (f := φ) (x := a) (y := b))
  · exact (mem_permOrbit_iff_sameCycle.mp hb).symm.trans (mem_permOrbit_iff_sameCycle.mp hc)

private noncomputable def fixedTilingsOrbitEquiv {α T : Type*}
    [Fintype α] [DecidableEq α] (φ : Equiv.Perm α) (σ : Equiv.Perm T) :
    {F : α → T // ∀ c, F (φ c) = σ (F c)} ≃
      ((θ : permOrbits φ) → {d : T // (σ ^ θ.val.card) d = d}) := by
  classical
  let orbit (c : α) : permOrbits φ := ⟨permOrbit φ c, mem_permOrbits_iff.mpr ⟨c, rfl⟩⟩
  let repr (θ : permOrbits φ) : α := (mem_permOrbits_iff.mp θ.property).choose
  have hrepr (θ : permOrbits φ) : permOrbit φ (repr θ) = θ.val :=
    (mem_permOrbits_iff.mp θ.property).choose_spec
  have hmem (θ : permOrbits φ) : repr θ ∈ θ.val :=
    hrepr θ ▸ mem_permOrbit_iff_sameCycle.mpr (Equiv.Perm.SameCycle.refl φ (repr θ))
  have hcycle (θ : permOrbits φ) : φ.IsCycleOn (θ.val : Set α) :=
    hrepr θ ▸ isCycleOn_permOrbit φ (repr θ)
  have reachable (c : α) : φ.SameCycle (repr (orbit c)) c :=
    mem_permOrbit_iff_sameCycle.mp <| (hrepr (orbit c)).symm ▸
      mem_permOrbit_iff_sameCycle.mpr (Equiv.Perm.SameCycle.refl φ c)
  let step (c : α) : ℕ := (reachable c).exists_nat_pow_eq.choose
  have hstep (c : α) : (φ ^ step c) (repr (orbit c)) = c :=
    (reachable c).exists_nat_pow_eq.choose_spec
  let extend (g : (θ : permOrbits φ) → {d : T // (σ ^ θ.val.card) d = d}) (c : α) : T :=
    (σ ^ step c) (g (orbit c)).val
  -- All exponents that reach the same cell agree modulo the size of its orbit.
  have extend_pow (g) (θ : permOrbits φ) (n : ℕ) :
      extend g ((φ ^ n) (repr θ)) = (σ ^ n) (g θ).val := by
    let c := (φ ^ n) (repr θ)
    have ho : orbit c = θ := Subtype.ext <|
      (permOrbit_eq_of_sameCycle
        ((Equiv.Perm.SameCycle.refl φ (repr θ)).pow_right (n := n))).symm.trans (hrepr θ)
    have he : (φ ^ step c) (repr θ) = (φ ^ n) (repr θ) := by
      simpa only [ho] using hstep c
    have hm : step c % θ.val.card = n % θ.val.card :=
      ((hcycle θ).pow_apply_eq_pow_apply (hmem θ)).mp he
    have hperiod : Function.IsPeriodicPt (σ : T → T) θ.val.card (g θ).val := by
      rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow]
      exact (g θ).property
    change (σ ^ step c) (g (orbit c)).val = (σ ^ n) (g θ).val
    rw [ho]
    simp only [Equiv.Perm.coe_pow]
    rw [← hperiod.iterate_mod_apply (step c), hm, hperiod.iterate_mod_apply n]
  have map_pow (F : {F : α → T // ∀ c, F (φ c) = σ (F c)}) (n : ℕ) (c : α) :
      F.val ((φ ^ n) c) = (σ ^ n) (F.val c) := by
    induction n with
    | zero => simp
    | succ n ih => simp only [pow_succ', Equiv.Perm.mul_apply, F.property, ih]
  refine
    { toFun := fun F θ => ⟨F.val (repr θ), ?_⟩
      invFun := fun g => ⟨extend g, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · simpa only [(hcycle θ).pow_card_apply (hmem θ)] using
      (map_pow F θ.val.card (repr θ)).symm
  · intro c
    calc
      extend g (φ c) = extend g ((φ ^ (step c + 1)) (repr (orbit c))) := by
        rw [pow_succ', Equiv.Perm.mul_apply, hstep]
      _ = (σ ^ (step c + 1)) (g (orbit c)).val := extend_pow g (orbit c) _
      _ = σ (extend g c) := by rw [pow_succ', Equiv.Perm.mul_apply]
  · intro F
    apply Subtype.ext
    funext c
    dsimp only
    change (σ ^ step c) (F.val (repr (orbit c))) = F.val c
    rw [← map_pow, hstep]
  · intro g
    funext θ
    apply Subtype.ext
    simpa only [pow_zero, Equiv.Perm.one_apply] using extend_pow g θ 0

/-- **Fixed tilings as a product over orbits.** Let $\alpha$ be a finite set of cells, $T$ a
finite set of tile designs, $\varphi$ a permutation of $\alpha$ and $\sigma$ a permutation of
$T$. The number of tilings $F : \alpha \to T$ with $F(\varphi(c)) = \sigma(F(c))$ for every
cell $c$ equals $\prod_{\theta} t(|\theta|)$, where $\theta$ runs over the orbits of $\varphi$
on $\alpha$, fixed cells included as orbits of size one, and $t(k)$ is the number of designs
fixed by $\sigma^k$.

No order hypothesis on $\sigma$ is needed.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 20. -/
public theorem fixedTilingCount_eq_orbit_product {α T : Type*}
    [Fintype α] [DecidableEq α] [Fintype T] [DecidableEq T]
    (φ : Equiv.Perm α) (σ : Equiv.Perm T) :
    fixedTilingCount φ σ =
      ∏ θ ∈ permOrbits φ, tileFixedCount σ θ.card := by
  classical
  calc
    fixedTilingCount φ σ = Fintype.card {F : α → T // ∀ c, F (φ c) = σ (F c)} := by
      rw [fixedTilingCount_eq_card_filter, Fintype.card_subtype]
    _ = Fintype.card ((θ : permOrbits φ) → {d : T // (σ ^ θ.val.card) d = d}) :=
      Fintype.card_congr (fixedTilingsOrbitEquiv φ σ)
    _ = _ := by
      rw [Fintype.card_pi]
      change (∏ θ : permOrbits φ, tileFixedCount σ (θ.val : Finset α).card) = _
      exact Finset.prod_coe_sort (permOrbits φ) (fun θ => tileFixedCount σ θ.card)

end MetaMathlibExt
