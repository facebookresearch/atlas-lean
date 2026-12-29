/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Internal.Upper

/-!
# Interpolation from a finite subfield

Over an infinite field of positive characteristic, consider a polynomial function of the upper
unitriangular entries. Suppose its degree on every right simple-root line is less than the size of
a finite subfield. Vanishing on all matrices of the subgroup over that subfield implies vanishing
everywhere (`interpolate`).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Jet

open Polynomial

variable {p n : ℕ} {K : Type} [Field K]

private lemma fixed_translate {G U : Type} [Monoid G] [Group U] [Finite U] [Fact p.Prime]
    [CharP K p] (hp : IsPGroup p U) (φ : U →* G) (f : G → K) (hne : f ≠ 0) :
    ∃ h : G → K, h ≠ 0 ∧ (∀ u : U, ∀ g : G, h (φ u * g) = h g) ∧
      ∀ P : (G → K) → Prop, P 0 → (∀ u : U, P (fun g => f (φ u * g))) →
        (∀ a b, P a → P b → P (a + b)) → (∀ a, P a → P (-a)) → P h := by
  classical
  let : Algebra (ZMod p) K := ZMod.algebra _ _
  let t : U → G → K := fun u g => f (φ u * g)
  let D := Submodule.span (ZMod p) (Set.range t)
  have : Module.Finite (ZMod p) D := Module.Finite.span_of_finite _ (Set.finite_range t)
  have : Finite D := Module.finite_of_finite (ZMod p)
  have ht (u : U) : t u ∈ D := Submodule.subset_span (Set.mem_range_self u)
  have sm (u : U) (a : G → K) (ha : a ∈ D) : (fun g => a (φ u⁻¹ * g)) ∈ D := by
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v,rfl⟩ := hx
      simpa only [t, map_mul, mul_assoc] using ht (v*u⁻¹)
    | zero => exact D.zero_mem
    | add x y _ _ hx hy => exact D.add_mem hx hy
    | smul c x _ hx => exact D.smul_mem c hx
  let act (u : U) (a : D) : D := ⟨_,sm u a a.2⟩
  let : MulAction U D := {
    smul := act
    one_smul a := by
      apply Subtype.ext; funext g
      change a.val (φ (1:U)⁻¹ * g) = a.val g
      simp
    mul_smul u v a := by
      apply Subtype.ext; funext g
      change a.val (φ (u*v)⁻¹ * g) = a.val (φ v⁻¹ * (φ u⁻¹ * g))
      simp [mul_assoc] }
  have hd : p ∣ Nat.card D := by
    let a : D := ⟨t 1, ht 1⟩
    have ha : a ≠ 0 := by
      intro h
      apply hne
      simpa only [a,t,map_one,one_mul,Submodule.coe_zero] using congrArg Subtype.val h
    have hx : Multiplicative.ofAdd a ^ p = 1 := by
      change p • a = 0
      rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]
    have ho := orderOf_eq_prime hx (fun h => ha (congrArg Multiplicative.toAdd h))
    have hv := orderOf_dvd_natCard (Multiplicative.ofAdd a)
    rwa [ho, Nat.card_congr (Multiplicative.toAdd : Multiplicative D ≃ D)] at hv
  have h0 : (0 : D) ∈ MulAction.fixedPoints U D := fun _ => rfl
  obtain ⟨b,hb,hb'⟩ := hp.exists_fixed_point_of_prime_dvd_card_of_fixed_point D hd h0
  refine ⟨b.val,fun h => hb' (Subtype.ext h.symm),?_,?_⟩
  · intro u g
    have he : b.val (φ (u⁻¹)⁻¹ * g) = b.val g := congrArg (fun x : D => x.val g) (hb u⁻¹)
    simpa only [inv_inv] using he
  intro P hz ht' ha _
  suffices ∀ y ∈ Submodule.span (ZMod p) (Set.range t), P y from this b.val b.2
  intro y hm
  induction hm using Submodule.span_induction with
  | mem x hx => obtain ⟨u,rfl⟩ := hx; exact ht' u
  | zero => exact hz
  | add x y _ _ hx hy => exact ha _ _ hx hy
  | smul c x _ hx =>
    rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul]
    suffices ∀ m : ℕ, P (m • x) from this _
    intro m
    induction m with
    | zero => rwa [zero_smul]
    | succ m ih => rw [succ_nsmul]; exact ha _ _ ih hx

/-- Polynomial functions of the upper-triangular matrix entries. -/
inductive Regular : (upper n K → K) → Prop
  | const (a : K) : Regular (fun _ => a)
  | entry (i j : Fin n) : Regular (fun g => g.val i j)
  | add {f g} : Regular f → Regular g → Regular (f + g)
  | mul {f g} : Regular f → Regular g → Regular (f * g)

private lemma Regular.neg {f : upper n K → K} (hf : Regular f) : Regular (-f) := by
  simpa only [show (fun _ : upper n K => (-1:K)) = -1 from rfl, neg_one_mul] using
    (Regular.const (-1)).mul hf

/-- Finite sums of polynomial functions of the matrix entries are polynomial. -/
lemma Regular.sum {α : Type} (s : Finset α) (f : α → upper n K → K)
    (h : ∀ i ∈ s, Regular (f i)) : Regular (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .const 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

private lemma Regular.left_mul {f : upper n K → K} (hf : Regular f) (g : upper n K) :
    Regular (fun x => f (g * x)) := by
  induction hf with
  | const => exact .const _
  | entry i j =>
    have he : (fun x : upper n K => (g*x).val i j) =
        ∑ k : Fin n, (fun _ => g.val i k) * (fun x : upper n K => x.val k j) := by
      funext x; simp [Matrix.mul_apply]
    rw [he]
    exact Regular.sum _ _ (fun _ _ => (.mul (.const _) (.entry _ _)))
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | mul _ _ h₁ h₂ => exact h₁.mul h₂

/-- Degree bound along all simple right-root orbits. -/
def Small (q : ℕ) (f : upper n K → K) : Prop :=
  ∀ g i, adjacent i → ∃ T : K[X], T.natDegree < q ∧ ∀ t, T.eval t = f (g * elt i t)

private def Arc (P : upper n K → K[X]) : Prop :=
  ∀ (R : Type) [CommRing R] (A : Type) (l : A → (R →+* K)) (γ : A → upper n K),
    (∀ i j, ∃ a : R, ∀ t, l t a = (γ t).val i j) →
    (∀ c : K, ∃ a : R, ∀ t, l t a = c) → ∃ Q : R[X], ∀ t, Q.map (l t) = P (γ t)

private lemma lift_regular {f : upper n K → K} (hf : Regular f) :
    ∃ (P : upper n K → K[X]) (D : ℕ), (∀ g, (P g).natDegree ≤ D) ∧
      (∀ g z, (P g).eval z = f (scale n z g)) ∧ Arc P := by
  induction hf with
  | const a =>
    refine ⟨fun _ => C a, 0, by simp, by simp, ?_⟩
    intro R _ A l γ _ hc
    obtain ⟨b,hb⟩ := hc a
    exact ⟨C b,fun t => by rw [map_C,hb]⟩
  | entry i j =>
    let m := j.val-i.val
    refine ⟨fun g => X ^ m * C (g.val i j), m, ?_, ?_, ?_⟩
    · intro g
      exact (natDegree_mul_le).trans (by simp)
    · intro g z; simp only [eval_mul, eval_pow, eval_X, eval_C]; rfl
    intro R _ A l γ h _
    obtain ⟨a,ha⟩ := h i j
    exact ⟨X ^ m * C a, fun t => by rw [Polynomial.map_mul, Polynomial.map_pow, map_X, map_C, ha]⟩
  | add _ _ ih jh =>
    obtain ⟨P,D,hD,he,hP⟩ := ih
    obtain ⟨Q,E,hE,hf,hQ⟩ := jh
    refine ⟨fun g => P g + Q g,max D E,fun g => (natDegree_add_le _ _).trans
      (max_le_max (hD g) (hE g)),by simp [he,hf],?_⟩
    intro R _ A l γ h hc
    obtain ⟨X,hX⟩ := hP R A l γ h hc
    obtain ⟨Y,hY⟩ := hQ R A l γ h hc
    exact ⟨X+Y, fun t => by rw [Polynomial.map_add,hX,hY]⟩
  | mul _ _ ih jh =>
    obtain ⟨P,D,hD,he,hP⟩ := ih
    obtain ⟨Q,E,hE,hf,hQ⟩ := jh
    refine ⟨fun g => P g * Q g,D+E,fun g => natDegree_mul_le.trans
      (Nat.add_le_add (hD g) (hE g)),by simp [he,hf],?_⟩
    intro R _ A l γ h hc
    obtain ⟨X,hX⟩ := hP R A l γ h hc
    obtain ⟨Y,hY⟩ := hQ R A l γ h hc
    exact ⟨X*Y, fun t => by rw [Polynomial.map_mul,hX,hY]⟩

private def Coords {A R : Type} [CommRing R] (l : A → (R →+* K)) (γ : A → upper n K) :=
  ∀ i j, ∃ a : R, ∀ t, l t a = (γ t).val i j

section Coords
variable {A R : Type} [CommRing R] {l : A → (R →+* K)}

private lemma Coords.const (h : ∀ c : K, ∃ a : R, ∀ t, l t a = c) (g : upper n K) :
    Coords l (fun _ => g) := fun _ _ => h _

private lemma Coords.mul {x y : A → upper n K} (hx : Coords l x) (hy : Coords l y) :
    Coords l (fun t => x t * y t) := by
  classical
  intro i j
  choose X hX using hx
  choose Y hY using hy
  refine ⟨∑ k, X i k * Y k j, ?_⟩
  intro t
  change _ = ((x t).val * (y t).val) i j
  simp only [_root_.map_sum, _root_.map_mul, hX, hY, Matrix.mul_apply]

private lemma Coords.tr (r : Root n) (a : R) (f : A → K) (h : ∀ t, l t a = f t) :
    Coords l (fun t => elt r (f t)) := by
  intro i j
  refine ⟨Matrix.transvection r.1.1 r.1.2 a i j, ?_⟩
  intro t
  change _ = Matrix.transvection r.1.1 r.1.2 (f t) i j
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  split_ifs <;> simp [h]

end Coords

/-- Over an infinite extension of a finite field, restriction detects vanishing of polynomial
functions on the unitriangular group whose degrees on simple right-root lines are below the base
field size. -/
theorem interpolate {F : Type} [Field F] [Finite F] [Infinite K] [Fact p.Prime] [CharP K p]
    {k : ℕ} (hq : Nat.card F = p ^ k) (φ : F →+* K) (f : upper n K → K)
    (hr : Regular f) (hs : Small (Nat.card F) f) (hz : ∀ u, f (cast n φ u) = 0) : f = 0 := by
  by_contra hne
  obtain ⟨h,hn,hfix,hcomb⟩ := fixed_translate (Flags.U_pgroup hq) (cast n φ) f hne
  have hreg : Regular h := hcomb Regular (.const 0) (fun u => hr.left_mul _)
    (fun _ _ => Regular.add)
    (fun _ => Regular.neg)
  have hzero : h 1 = 0 := hcomb (fun x => x 1 = 0) rfl (fun u => by simp [hz])
    (fun _ _ hx hy => by simp [hx,hy]) (fun _ hx => by simp [hx])
  have hsmall : Small (Nat.card F) h := by
    apply hcomb
    · intro g i _; exact ⟨0,by simp,by simp⟩
    · intro u g i hi
      simpa only [mul_assoc] using hs (cast n φ u * g) i hi
    · intro a b ha hb g i hi
      obtain ⟨A,hd,hA⟩ := ha g i hi
      obtain ⟨B,he,hB⟩ := hb g i hi
      exact ⟨A+B, (natDegree_add_le _ _).trans_lt (max_lt hd he), by simp [hA,hB]⟩
    intro a ha g i hi
    obtain ⟨A,hd,hA⟩ := ha g i hi
    exact ⟨-A, by simpa using hd, by simp [hA]⟩
  classical
  obtain ⟨P,D,hD,he,hA⟩ := lift_regular hreg
  let _ := Fintype.ofFinite F
  let s := Finset.univ.image φ
  have hcard : s.card = Nat.card F := by
    rw [Finset.card_image_of_injective _ φ.injective, Finset.card_univ, Nat.card_eq_fintype_card]
  have hc : ∀ c : K, ∃ a : K[X], ∀ t, evalRingHom t a = c :=
    fun c => ⟨C c,by simp⟩
  have ht (r : Root n) : Coords (evalRingHom (R := K)) (fun t => elt r t) :=
    Coords.tr r X _ (by simp)
  have h0 : P 1 = 0 := by
    apply Polynomial.funext; intro z
    rw [he, _root_.map_one, hzero, eval_zero]
  have hP : ∀ g, P g = 0 := by
    refine vanishing s (hcard.symm ▸ Nat.card_pos) elt elt_zero adjacent generate
      (fun g i _ => conjugate g i)
      P ⟨D,hD⟩ h0 ?_ ?_ ?_ ?_
    · intro g i
      exact hA K[X] K (evalRingHom (R := K)) _ ((ht i).mul (.const hc g)) hc
    · intro g i w
      let l : (K × K) → (K[X][X] →+* K) := fun b => evalEvalRingHom b.1 b.2
      have hc' : ∀ c : K, ∃ a : K[X][X], ∀ t, l t a = c := by
        intro c; exact ⟨C (C c),by simp [l]⟩
      have hw : Coords l (fun t => walk elt w t.1) := by
        induction w with
        | nil => simpa [walk] using Coords.const hc' (1 : upper n K)
        | cons r w ih =>
          exact (Coords.tr r.1 (C (C r.2 * X)) (fun t : K × K => r.2*t.1)
            (l := l) (by simp [l])).mul ih
      have hv : Coords l (fun b => elt i b.2) := Coords.tr i X _ (by simp [l])
      obtain ⟨Q,hQ⟩ := hA K[X][X] (K × K) l _ (hv.mul (hw.mul (.const hc' g))) hc'
      exact ⟨Q,fun t a => hQ (t,a)⟩
    · intro i
      let d := i.1.2.val - i.1.1.val
      refine ⟨d, Nat.sub_pos_of_lt i.2, ?_⟩
      intro g a ha z hz
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨u,hu⟩ := cast_root φ i a
      rw [he,he,_root_.map_mul, scale_elt]
      have haz : z⁻¹ ^ d * (φ a * z^d) = φ a := by
        rw [mul_left_comm, inv_pow, inv_mul_cancel₀ (pow_ne_zero d hz), mul_one]
      rw [haz, ← hu, hfix]
    · intro g i hi
      obtain ⟨Q,hQ⟩ := hA K[X] K (evalRingHom (R := K)) _
        ((Coords.const hc g).mul (ht i)) hc
      refine ⟨Q,hQ,?_⟩
      intro z
      obtain ⟨R,hR,hr'⟩ := hsmall (scale n z g) i hi
      let c := z ^ (i.1.2.val - i.1.1.val)
      refine ⟨R.comp (C c * X), ?_, ?_⟩
      · rw [hcard, natDegree_comp]
        exact lt_of_le_of_lt (show R.natDegree * (C c * X).natDegree ≤ R.natDegree from
          (Nat.mul_le_mul_left _ (show (C c * X).natDegree ≤ 1 from
            natDegree_mul_le.trans (by simp))).trans (Nat.mul_one _).le) hR
      intro t
      rw [eval_comp, eval_mul, eval_C, eval_X, hr', he, _root_.map_mul, scale_elt]
  apply hn
  funext g
  have h := he g 1
  rw [scale_one, hP, eval_zero] at h
  exact h.symm

end MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Jet
