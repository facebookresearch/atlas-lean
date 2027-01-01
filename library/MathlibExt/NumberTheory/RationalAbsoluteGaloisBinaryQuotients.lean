/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.Tactic
import MathlibExt.NumberTheory.RationalMultiquadraticSupport

/-!
# Dense finite-index subgroups of the absolute Galois group of the rationals

## References

* J. S. Milne, *Fields and Galois Theory*, Proposition 7.29 and Remark 7.30.
-/
namespace IntermediateField
open Polynomial Module
open scoped IntermediateField
noncomputable section
private abbrev Qbar :=
  AlgebraicClosure ℚ

private def rt (v : Option Nat.Primes) : Qbar :=
  (IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ Qbar (v.elim (-1) fun p => (p.val : ℚ)))
    (by decide : 0 < 2)).choose

private lemma sq (v : Option Nat.Primes) :
    rt v ^ 2 = algebraMap ℚ Qbar (v.elim (-1) fun p => (p.val : ℚ)) :=
  (IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ Qbar (v.elim (-1) fun p => (p.val : ℚ)))
    (by decide : 0 < 2)).choose_spec

private lemma rn (v : Option Nat.Primes) : rt v ≠ 0 := by
  intro e; have h := sq v; rw [e, zero_pow two_ne_zero, eq_comm, map_eq_zero] at h
  cases v with
  | none => norm_num at h
  | some p => exact p.prop.ne_zero (by simpa using h)

private abbrev G :=
  Gal(Qbar/ℚ)

private abbrev P2 :=
  ZMod 2

local instance rationalSignDiscreteTopology : TopologicalSpace P2 :=
  ⊥

local instance rationalSignIsDiscrete : DiscreteTopology P2 :=
  ⟨rfl⟩

private noncomputable def bit (g : G) (v : Option Nat.Primes) : P2 := by
  classical exact if g (rt v) = rt v then 0 else 1

private lemma alternatives (g : G) (v : Option Nat.Primes) :
    g (rt v) = rt v ∨ g (rt v) = -rt v := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp; rw [← map_pow, sq, AlgEquiv.commutes]

private noncomputable def signMap : G →* Multiplicative (Option Nat.Primes → P2)
    where
  toFun g := Multiplicative.ofAdd (bit g)
  map_one' := by apply Multiplicative.toAdd.injective; funext v; simp [bit]
  map_mul' g h := by
    apply Multiplicative.toAdd.injective; funext v
    change bit (g * h) v = bit g v + bit h v; have nz := neg_ne_self.mpr (rn v)
    rcases alternatives g v with a | a <;> rcases alternatives h v with b | b <;>
      simp [bit, AlgEquiv.mul_apply, a, b, nz, show (1 : P2) + 1 = 0 by decide]

private lemma bitContinuous (v : Option Nat.Primes) : Continuous (fun g : G => bit g v) := by
  classical
  have h := stabilizer_isOpen_of_isIntegral (K := ℚ) (rt v)
  have c := (⟨MulAction.stabilizer G (rt v), h⟩ : OpenSubgroup G).isClosed
  change
    Continuous (fun g : G => if g ∈ MulAction.stabilizer G (rt v) then (0 : P2) else 1)
  exact
    continuous_const.if
      (by
        rw [(show IsClopen {x : G | x ∈ MulAction.stabilizer G (rt v)} from
              ⟨c, h⟩).frontier_eq]
        simp)
      continuous_const

private lemma realize (S : Finset (Option Nat.Primes)) (a : Option Nat.Primes → P2) :
    ∃ g : G, ∀ v ∈ S, bit g v = a v := by
  classical
  obtain ⟨gal, -, -, signs⟩ := rational_multiquadratic_support_pairing_of_sq rt sq S
  let K := adjoin ℚ (rt '' (S : Set (Option Nat.Primes))); let normalK : Normal ℚ K := gal.to_normal
  obtain ⟨h, ⟨hh, -⟩, -⟩ := signs (fun v => decide (a v.val ≠ 0))
  obtain ⟨g, hg⟩ := AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := K) Qbar h
  refine ⟨g, ?_⟩; intro v hv; let j : S := ⟨v, hv⟩
  have eq := AlgEquiv.restrictNormal_commutes g K ⟨rt j, subset_adjoin ℚ _ ⟨j, j.prop, rfl⟩⟩
  change (algebraMap K Qbar) ((AlgEquiv.restrictNormalHom K g) ⟨rt j, _⟩) = g (rt v) at eq
  rw [hg, hh] at eq
  have binary : ∀ t : P2, t = 0 ∨ t = 1 := by decide
  have vm : algebraMap K Qbar ⟨rt j, subset_adjoin ℚ _ ⟨j, j.prop, rfl⟩⟩ = rt v := rfl
  rcases binary (a v) with z | z
  · have hz : decide (a j.val ≠ 0) = false := by change decide (a v ≠ 0) = false; simp [z]
    rw [hz] at eq; simp only [Bool.false_eq_true, ite_false, vm] at eq
    simp [bit, eq.symm, z]
  · have hz : decide (a j.val ≠ 0) = true := by
      change decide (a v ≠ 0) = true; rw [z]
      decide
    rw [hz] at eq; simp only [ite_true, map_neg, vm] at eq
    simp [bit, eq.symm, neg_ne_self.mpr (rn v), z]

private lemma signOnto : Function.Surjective signMap := by
  intro b; let a := Multiplicative.toAdd b
  let t (s : Finset (Option Nat.Primes)) : Set G := {g | ∀ v ∈ s, bit g v = a v}
  have cl (s) : IsClosed (t s) := by
    rw [show t s = ⋂ v ∈ s, {g : G | bit g v = a v} by
    ext g; simp [t]]
    exact
      isClosed_iInter fun v =>
        isClosed_iInter fun _ => isClosed_eq (bitContinuous v) continuous_const
  have ne (s) : (t s).Nonempty := realize s a
  have dr : Directed (· ⊇ ·) t := fun s u =>
    ⟨s ∪ u, fun _ h i hi => h i (Finset.mem_union_left _ hi), fun _ h i hi =>
      h i (Finset.mem_union_right _ hi)⟩
  obtain ⟨g, hg⟩ :=
    IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t dr ne
      (fun s => (cl s).isCompact) cl
  exact
    ⟨g,
      Multiplicative.toAdd.injective
        (funext fun i => Set.mem_iInter.mp hg { i } i (Finset.mem_singleton_self _))⟩

private lemma signCont : Continuous signMap :=
  continuous_pi fun i => bitContinuous i

open Filter Topology Function

private lemma binary (b : P2) : b = 0 ∨ b = 1 :=
  (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) b

private lemma limiting (b : ℕ → P2) : ∃ x, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), b n = x := by
  rcases
    Ultrafilter.eventually_or.mp
      (Eventually.of_forall fun n => binary (b n) :
        ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), b n = 0 ∨ b n = 1) with
    h | h
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩

private noncomputable def ul (b : ℕ → P2) : P2 :=
  (limiting b).choose

private lemma ulEq {b : ℕ → P2} {v : P2}
    (hv : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), b n = v) : ul b = v := by
  obtain ⟨n, h, k⟩ := ((limiting b).choose_spec.and hv).exists; exact h.symm.trans k

private noncomputable def ix : ℕ × ℕ ≃ Option Nat.Primes :=
  Classical.choice nonempty_equiv_of_countable

private noncomputable def along (a : ℕ → ℕ) : (Option Nat.Primes → P2) →+ P2
    where
  toFun f := ul (fun n => f (ix (n, a n)))
  map_zero' := ulEq (Eventually.of_forall fun _ => rfl)
  map_add' f
    g := by
    apply ulEq
    filter_upwards [(limiting (fun n => f (ix (n, a n)))).choose_spec,
      (limiting (fun n => g (ix (n, a n)))).choose_spec] with n h k
    exact congrArg₂ (· + ·) h k

private lemma along_const_on (w : Option Nat.Primes → P2) (a : ℕ → ℕ) {x : P2}
    (h : ∀ᶠ n in atTop, w (ix (n, a n)) = x) : along a w = x :=
  ulEq (h.filter_mono Nat.hyperfilter_le_atTop)

private lemma signDense {W : Type*} [AddGroup W] (f : (Option Nat.Primes → P2) →+ W)
    (van : ∀ b : Option Nat.Primes → P2, (Function.support b).Finite → f b = 0) :
    Dense (((f.toMultiplicative.comp signMap).ker : Set G)) := by
  classical
  let h := f.toMultiplicative.comp signMap; let U := h.ker.topologicalClosure
  let J := U.map signMap
  have cl : IsClosed (J : Set (Multiplicative (Option Nat.Primes → P2))) :=
    signCont.isClosedMap _ h.ker.isClosed_topologicalClosure
  have dense : Dense (J : Set (Multiplicative (Option Nat.Primes → P2))) := by
    apply dense_iff_inter_open.mpr; rintro B op ⟨b, hb⟩
    change IsOpen (X := Option Nat.Primes → P2) B at op
    obtain ⟨I, u, hi, hu⟩ := isOpen_pi_iff.mp op b hb
    let w (i : Option Nat.Primes) : P2 := if i ∈ I then b.toAdd i else 0
    have wh : (Function.support w).Finite :=
      I.finite_toSet.subset fun i si => by
        change i ∈ I; by_contra neg
        exact si (by simp [w, neg])
    obtain ⟨g, hg⟩ := signOnto (Multiplicative.ofAdd w)
    refine
      ⟨Multiplicative.ofAdd w, hu (fun i hx => ?_), g,
        Subgroup.le_topologicalClosure _ (show g ∈ h.ker from ?_), hg⟩
    · change i ∈ I at hx; change w i ∈ u i; rw [show w i = b.toAdd i by
      simp [w, hx]]
      exact (hi i hx).2
    · change f.toMultiplicative (signMap g) = 1; rw [hg]; exact van w wh
  have full : J = ⊤ := SetLike.ext' (cl.closure_eq.symm.trans dense.closure_eq)
  have ker : signMap.ker ≤ U := fun x hx =>
    Subgroup.le_topologicalClosure _
      (show x ∈ h.ker by
        change f.toMultiplicative (signMap x) = 1
        rw [show signMap x = 1 from hx, map_one])
  have all : U = ⊤ := by
    rw [← Subgroup.comap_map_eq_self ker, show U.map signMap = ⊤ from full,
      Subgroup.comap_top]
  rw [dense_iff_closure_eq]; exact congrArg SetLike.coe all

private lemma finiteVanish (w : Option Nat.Primes → P2) (h : (Function.support w).Finite)
    (a : ℕ → ℕ) :
    along a w = 0 := by
  apply along_const_on; rw [← Nat.cofinite_eq_atTop]; apply Filter.eventually_cofinite.mpr
  have inj : Injective (fun n => ix (n, a n)) := fun i j e =>
    congrArg Prod.fst (ix.injective e)
  exact h.preimage inj.injOn

private noncomputable def nMap (n : ℕ) : (Option Nat.Primes → P2) →+ (Fin n → P2) :=
  AddMonoidHom.pi fun i => along (fun _ => i.val)

private lemma nOnto (n : ℕ) : Surjective (nMap n) := by
  intro y; let w (i : Option Nat.Primes) : P2 := if h : (ix.symm i).2 < n then y ⟨_, h⟩ else 0
  exact
    ⟨w,
      funext fun j =>
        along_const_on w _ (Eventually.of_forall fun i => by simp [w, j.isLt])⟩

private lemma idx {T : Type*} [Group T] (f : G →* T) (h : Surjective f) :
    f.ker.index = Nat.card T :=
  Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f h).toEquiv

private lemma notOpen {T : Type*} [Group T] [Nontrivial T] (f : G →* T) (h : Surjective f)
    (d : Dense (f.ker : Set G)) : ¬IsOpen (f.ker : Set G) := by
  intro op; have cl := (⟨f.ker, op⟩ : OpenSubgroup G).isClosed
  have all : (f.ker : Set G) = Set.univ := cl.closure_eq.symm.trans d.closure_eq
  obtain ⟨y, hy⟩ := exists_ne (1 : T); obtain ⟨x, rfl⟩ := h y
  exact hy (show x ∈ f.ker by change x ∈ (f.ker : Set G); rw [all]; trivial)

private noncomputable def path (b : ℕ → Bool) (n : ℕ) : ℕ :=
  Encodable.encode (List.ofFn (fun j : Fin n => b j.val))

private noncomputable def branchChar (b : ℕ → Bool) : G →* Multiplicative P2 :=
  (along (path b)).toMultiplicative.comp signMap

private lemma branchOnto (b) : Surjective (branchChar b) := by
  intro y
  obtain ⟨g, hg⟩ := signOnto (Multiplicative.ofAdd (fun _ => y.toAdd))
  exact
    ⟨g, by
      change (along _).toMultiplicative (signMap g) = _; rw [hg]
      exact along_const_on _ _ (Eventually.of_forall fun _ => rfl)⟩

private lemma branchInj : Injective (fun b => (branchChar b).ker) := by
  classical
  intro b c eq; by_contra ne
  obtain ⟨j, hj⟩ : ∃ j, b j ≠ c j := by simpa only [not_forall] using mt funext ne
  have diverge : ∀ᶠ n in atTop, path b n ≠ path c n := by
    filter_upwards [eventually_gt_atTop j] with n hn; intro h
    have he := Encodable.encode_injective h; have val := List.ofFn_injective he
    exact hj (congrFun val ⟨j, hn⟩)
  let w (v : Option Nat.Primes) : P2 := if (ix.symm v).2 = path b (ix.symm v).1 then 1 else 0
  have a : along (path b) w = 1 :=
    along_const_on _ _ (Eventually.of_forall fun n => by simp [w])
  have z : along (path c) w = 0 :=
    along_const_on _ _ (diverge.mono fun n hn => by simp [w, hn.symm])
  obtain ⟨g, hg⟩ := signOnto (Multiplicative.ofAdd w)
  have hg0 : g ∈ (branchChar c).ker := by
    change (along _).toMultiplicative (signMap g) = 1; rw [hg]; exact z
  change (branchChar b).ker = (branchChar c).ker at eq; rw [← eq] at hg0
  change (along _).toMultiplicative (signMap g) = 1 at hg0; rw [hg] at hg0
  exact one_ne_zero (a.symm.trans hg0)

private lemma countOpen : Set.Countable {H : Subgroup G | IsOpen (H : Set G)} := by
  have ct : Countable Qbar :=
    Cardinal.mk_le_aleph0_iff.mp
      (by simpa using Algebra.IsAlgebraic.cardinalMk_le_max ℚ Qbar)
  apply (Set.countable_range (fun x : Qbar => ℚ⟮x⟯.fixingSubgroup)).mono
  intro H ho; let J : ClosedSubgroup G := ⟨H, (⟨H, ho⟩ : OpenSubgroup G).isClosed⟩
  let L := fixedField H
  have e : L.fixingSubgroup = H := InfiniteGalois.fixingSubgroup_fixedField J
  have dim : FiniteDimensional ℚ L := (InfiniteGalois.isOpen_iff_finite L).mp (e ▸ ho)
  obtain ⟨x, hx⟩ := Field.exists_primitive_element ℚ L
  have topMap : IntermediateField.map L.val ⊤ = L := by
    ext w
    change (∃ z : L, z ∈ (⊤ : IntermediateField ℚ L) ∧ z.val = w) ↔ w ∈ L
    exact ⟨fun ⟨z, _, hz⟩ => hz ▸ z.2, fun hw => ⟨⟨w, hw⟩, trivial, rfl⟩⟩
  have eq : ℚ⟮x.val⟯ = L := by
    have h := congrArg (IntermediateField.map L.val) hx
    simpa [adjoin_map, topMap] using h
  exact ⟨x.val, (congrArg IntermediateField.fixingSubgroup eq).trans e⟩

/--
**Dense normal subgroups of binary-power index in the rational absolute Galois group.**
For each positive integer $n$ there is a dense nonopen normal subgroup of index $2^n$. The
signs on the square roots of the primes and of minus one can be specified simultaneously.
There are uncountably many index-two subgroups but only countably many open ones.

Source: J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10, Proposition 7.29 and Remark 7.30, p. 103. Milne uses the full product of quadratic sign coordinates; the explicit family of distinct kernels is derived here.
-/
public theorem rational_absolute_galois_dense_binary_quotients :
    let E := AlgebraicClosure ℚ
    let G := Gal(E/ℚ)
    let I := Option Nat.Primes
    letI _rationalBinarySignTopology : TopologicalSpace (ZMod 2) := ⊥
    ∃ (r : I → E) (π : G →* Multiplicative (I → ZMod 2)),
      (∀ i, r i ^ 2 = (i.elim (-1 : ℚ) (fun p => (p.val : ℚ)) : E)) ∧
        Function.Surjective π ∧ Continuous π ∧
          (∀ σ i, σ (r i) = if (π σ).toAdd i = 0 then r i else -r i) ∧
            (∀ n : ℕ,
                0 < n →
                  ∃ f : G →* Multiplicative (Fin n → ZMod 2),
                    Function.Surjective f ∧
                      f.ker.index = 2 ^ n ∧
                        Dense (f.ker : Set G) ∧ ¬IsOpen (f.ker : Set G)) ∧
              (∃ H : (ℕ → Bool) ↪ Subgroup G,
                  ∀ b,
                    (H b).index = 2 ∧
                      (H b).Normal ∧ Dense (H b : Set G) ∧ ¬IsOpen (H b : Set G)) ∧
                Set.Countable {H : Subgroup G | H.index = 2 ∧ IsOpen (H : Set G)} := by
  classical
  intro E G I
  refine ⟨rt, signMap, ?_, signOnto, signCont, ?_, ?_, ?_, countOpen.mono (fun _ h => h.2)⟩
  · intro i; cases i <;> exact sq _
  · intro g i; change g (rt i) = if bit g i = 0 then _ else _
    rcases alternatives g i with h | h <;> simp [bit, h, neg_ne_self.mpr (rn i)]
  · intro n hn; let f := (nMap n).toMultiplicative.comp signMap
    have sur : Surjective f := (nOnto n).comp signOnto
    have non : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have den := signDense (nMap n) (fun w h => funext fun i => finiteVanish w h _)
    refine ⟨f, sur, ?_, den, notOpen f sur den⟩; rw [idx _ sur]
    change Nat.card (Fin n → ZMod 2) = _; simp
  · refine ⟨⟨_, branchInj⟩, fun b => ?_⟩; let f := branchChar b; have sur := branchOnto b
    have den := signDense (along (path b)) (fun w h => finiteVanish w h _)
    exact
      ⟨(idx f sur).trans (by change Nat.card (ZMod 2) = 2; simp),
        show f.ker.Normal from inferInstance, den, notOpen f sur den⟩


end
end IntermediateField
