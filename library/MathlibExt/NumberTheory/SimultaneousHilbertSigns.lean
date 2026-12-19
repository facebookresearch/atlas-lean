/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Rat.PrescribedSquareClasses
public import MathlibExt.NumberTheory.Padics.HilbertSymbol.ProductFormula
import MathlibExt.NumberTheory.Rat.LocalGlobal

/-!
# Simultaneous global realization of Hilbert signs

Approximate the common local parameters by a rational square class. Include the real
place, the prime $2$, the places where any fixed coefficient is not a unit and the places
with a requested negative sign (even two units can have $(-1,-1)_2=-1$).
Away from these places only one auxiliary prime can cause a discrepancy. Reciprocity
for each row determines its sign at that last prime.

## References

* Pete L. Clark, *Quadratic Forms over Global Fields*, §2.1, Theorem 9, pp. 4–5,
  <https://web.archive.org/web/20210107203231id_/http://math.uga.edu/~pete/qforms-global.pdf>.
-/

namespace MathlibExt.NumberTheory

open Rat Rat.Place Filter Set Function HilbertSymbol

private noncomputable abbrev atPlace (v : Place) := Units.map (embedding v).toMonoidHom
private noncomputable abbrev sym (u b : ℚˣ) (v : Place) :=
  hilbertSymbol (CompletedField v) (atPlace v u) (atPlace v b)
private lemma invsq {F : Type*} [Field F] {a x b : Fˣ} {s : F} (h : (a : F) = x * s ^ 2) :
    hilbertSymbol F a b=hilbertSymbol F x b := by
  have ne : s≠0 := fun he ↦ by simp [he] at h
  have e : a = x * Units.mk0 s ne ^ 2 := Units.ext (by simpa using h)
  rw [e, hilbertSymbol.mul_sq_left]
private lemma almost_unit (x : ℚˣ) : ∀ᶠ p : Nat.Primes in cofinite,
    ‖embedding (.finite p) x‖ = 1 := by
  let m := (x:ℚ).num.natAbs * (x:ℚ).den
  have hm : m ≠ 0 :=
    mul_ne_zero (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr x.ne_zero)) (x:ℚ).den_nz
  have finite := (Set.finite_le_nat m).preimage
    (show Set.InjOn (Subtype.val : Nat.Primes → ℕ) _ from Subtype.val_injective.injOn)
  filter_upwards [finite.compl_mem_cofinite] with p hp
  let : Fact p.val.Prime := ⟨p.prop⟩
  exact Padic.norm_ratCast_eq_one_of_not_dvd (fun d ↦ hp (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) d))
private lemma odd_unit {p : Nat.Primes} (odd : p.val ≠ 2) {a b : ℚˣ}
    (ha : ‖embedding (.finite p) a‖ = 1) (hb : ‖embedding (.finite p) b‖ = 1) :
    sym a b (.finite p)=1 := by
  let : Fact p.val.Prime := ⟨p.prop⟩
  have lift (u : ℚˣ) (h : ‖embedding (.finite p) u‖=1) : ∃ w : ℤ_[p]ˣ,
      unitZpToQp w = Units.map (Rat.castHom ℚ_[p]).toMonoidHom u := by
    exact ⟨PadicInt.mkUnits (u := ((u:ℚ):ℚ_[p])) h,
      Units.ext (by rw [unitZpToQp_coe]; exact PadicInt.mkUnits_eq _)⟩
  obtain ⟨u,eu⟩ := lift a ha; obtain ⟨v,ev⟩ := lift b hb
  change padicHilbertSymbol p (Units.map (Rat.castHom ℚ_[p]).toMonoidHom a)
    (Units.map (Rat.castHom ℚ_[p]).toMonoidHom b)=1
  rw [← eu,← ev]; exact hilbert_symbol_units_eq_one_of_odd p.val odd u v
private lemma lastSign {α : Type*} (q : α) {f g : α → ℤ}
    (hf : (mulSupport f).Finite) (hg : (mulSupport g).Finite)
    (nz : ∀ x, g x ≠ 0) (away : ∀ x ≠ q, f x = g x) (total : ∏ᶠ x, f x = ∏ᶠ x, g x) :
    f q = g q := by
  classical
  let S := insert q (hf.toFinset ∪ hg.toFinset)
  have hq : q∈S := Finset.mem_insert_self ..
  rw [finprod_eq_prod_of_mulSupport_subset f (s := S) (fun x hx ↦
      Finset.mem_insert_of_mem (Finset.mem_union_left _ (hf.mem_toFinset.mpr hx))),
    finprod_eq_prod_of_mulSupport_subset g (s := S) (fun x hx ↦
      Finset.mem_insert_of_mem (Finset.mem_union_right _ (hg.mem_toFinset.mpr hx))),
    ← S.mul_prod_erase f hq,← S.mul_prod_erase g hq] at total
  have eq : ∏ x ∈ S.erase q, f x=∏ x ∈ S.erase q, g x :=
    Finset.prod_congr rfl fun x hx ↦ away x (Finset.ne_of_mem_erase hx)
  rw [eq] at total; exact mul_right_cancel₀ (Finset.prod_ne_zero_iff.mpr fun x _ ↦ nz x) total

/-- **A table of Hilbert signs is global exactly when its rows and columns are compatible.**
Let finitely many coefficients $a_i \in \mathbb Q^\times$ and integers $\varepsilon_{i,v}$ be
given, one for each coefficient and each place $v$ of $\mathbb Q$ (the primes and the real
place $\infty$), and write $(\cdot,\cdot)_v$ for the Hilbert symbol of the completion
$\mathbb Q_v$ (with $\mathbb Q_\infty = \mathbb R$). There is $u \in \mathbb Q^\times$ with
$(u,a_i)_v=\varepsilon_{i,v}$ for all $i$ and $v$ if and only if both: for each $i$, only
finitely many primes $p$ have $\varepsilon_{i,p} \ne 1$ and
$\varepsilon_{i,\infty}\prod_p \varepsilon_{i,p}=1$; and at each place $v$ (the real one
included) a single $x_v \in \mathbb Q_v^\times$ has $(x_v,a_i)_v=\varepsilon_{i,v}$ for every $i$.
The second condition forces every $\varepsilon_{i,v}$ to be $\pm 1$, the only values of a
Hilbert symbol.

Source: Pete L. Clark, *Quadratic Forms over Global Fields*, §2.1, Theorem 9, pp. 4–5,
<https://web.archive.org/web/20210107203231id_/http://math.uga.edu/~pete/qforms-global.pdf>.
The proof via one auxiliary prime includes details derived here. -/
public theorem simultaneous_hilbert_signs {ι : Type*} [Finite ι] (a : ι → ℚˣ) (ε : ι → Place → ℤ) :
    let loc (i : ι) (v : Place) (x : (CompletedField v)ˣ) :=
      hilbertSymbol (CompletedField v) x (Units.map (embedding v).toMonoidHom (a i))
    (∃ u : ℚˣ, ∀ i v, loc i v (Units.map (embedding v).toMonoidHom u) = ε i v) ↔
      (∀ i, {p : Nat.Primes | ε i (.finite p) ≠ 1}.Finite ∧
        ε i .infinite * ∏ᶠ p : Nat.Primes, ε i (.finite p) = 1) ∧
      ∀ v, ∃ x : (CompletedField v)ˣ, ∀ i, loc i v x = ε i v := by
  classical
  intro loc
  have pf (u : ℚˣ) (i : ι) : {p : Nat.Primes | sym u (a i) (.finite p) ≠ 1}.Finite ∧
      sym u (a i) .infinite * ∏ᶠ p : Nat.Primes, sym u (a i) (.finite p) = 1 :=
    Rat.hilbertSymbol_product_formula ..
  constructor
  · rintro ⟨u,h⟩
    refine ⟨fun i ↦ ?_,fun v ↦ ⟨atPlace v u,fun i ↦ h i v⟩⟩
    simp_rw [← h i]; exact pf u i
  · rintro ⟨rows,col⟩; choose x hx using col
    let good (p : Nat.Primes) := p.val≠2 ∧ ∀ i, ε i (.finite p)=1 ∧ ‖embedding (.finite p) (a i)‖=1
    have goodEv : ∀ᶠ p in cofinite, good p := by
      have e : ∀ᶠ p : Nat.Primes in cofinite, p≠⟨2,Nat.prime_two⟩ := eventually_cofinite_ne _
      apply (e.and (eventually_all.mpr fun i ↦
        (eventually_cofinite.mpr (rows i).1).and (almost_unit (a i)))).mono
      intro p Hp; exact ⟨fun eq ↦ Hp.1 (Subtype.ext eq),Hp.2⟩
    let bad := (eventually_cofinite.mp goodEv).toFinset
    let S := insert Place.infinite (bad.image Place.finite)
    obtain ⟨u,q,un,hS,hlocal,hout⟩ := Rat.Place.exists_mem_squareClass S (fun v ↦ x v.val)
    let U := Units.mk0 u un
    have inside (v : Place) (h : v∈S) (i : ι) : sym U (a i) v=ε i v := by
      obtain ⟨w,ew⟩ := hlocal ⟨v,h⟩
      exact (invsq (a := atPlace v U) (b := atPlace v (a i)) ew).trans (hx v i)
    have realEq (i : ι) := inside .infinite (Finset.mem_insert_self ..) i
    have outside (p : Nat.Primes) (h : p≠q) (i : ι) : sym U (a i) (.finite p)=ε i (.finite p) := by
      by_cases vS : Place.finite p∈S
      · exact inside _ vS i
      have G : good p := by
        by_contra no; apply vS; apply Finset.mem_insert_of_mem
        exact Finset.mem_image_of_mem _ ((eventually_cofinite.mp goodEv).mem_toFinset.mpr no)
      rw [(G.2 i).1]; apply odd_unit G.1 _ (G.2 i).2
      exact (embedding_norm_eq_absoluteValue (.finite p) u).trans (hout p vS h)
    refine ⟨U,fun i v ↦ ?_⟩; cases v with
    | infinite => exact realEq i
    | finite p =>
      by_cases eq : p=q
      · subst p
        have nz (v : Place) : ε i v≠0 := by
          rw [← hx v i]; change hilbertSymbol _ (x v) (atPlace v (a i))≠0
          rcases hilbertSymbol.eq_one_or_neg_one (x v) (atPlace v (a i)) with h|h <;>
            rw [h] <;> decide
        apply lastSign q (pf U i).1 (rows i).1 (fun k ↦ nz (.finite k)) (fun k h ↦ outside k h i)
        apply mul_left_cancel₀ (nz .infinite)
        rw [← realEq i,(pf U i).2,realEq i,(rows i).2]
      · exact outside p eq i

end MathlibExt.NumberTheory
