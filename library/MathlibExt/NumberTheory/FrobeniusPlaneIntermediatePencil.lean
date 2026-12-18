/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.RatFunc.IntermediateField
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.Tactic

/-!
# A pencil in a nonsimple inseparable rational function extension

## References

* J. S. Milne, *Fields and Galois Theory*, v5.10, Example 5.5.
-/

open IntermediateField Polynomial Module
open scoped IntermediateField
namespace RatFunc

private lemma adjp {k E : Type*} [Field k] [Field E] [Algebra k E]
    (S : IntermediateField k E) (p : ℕ) [Fact p.Prime] [CharP E p] (u : E)
    (hp : u ^ p ∈ S) (hn : u ∉ S) : finrank S S⟮u⟯=p := by
  let a : S := ⟨u^p,hp⟩
  let f : S[X] := Polynomial.X^p-Polynomial.C a
  have ir : Irreducible f := irreducible_X_pow_sub_C_of_prime Fact.out (by
    intro b he; apply hn; have hh : (b.val)^p=u^p := congrArg Subtype.val he
    exact (frobenius_inj E p hh) ▸ b.2)
  have hm : f.Monic := monic_X_pow_sub_C _ (Fact.out : Nat.Prime p).ne_zero
  have he : aeval u f=0 := by simp [f,a]
  rw [adjoin.finrank (show IsIntegral S u from ⟨f,hm,he⟩),
    ←minpoly.eq_of_irreducible_of_monic ir he hm]
  exact natDegree_X_pow_sub_C a

private lemma coord_notin (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] :
    (X : RatFunc K) ∉ K⟮(X : RatFunc K)^p⟯ := by
  intro h
  have top : K⟮(X : RatFunc K)^p⟯=⊤ := top_unique (RatFunc.adjoin_X (K := K) ▸
    adjoin_simple_le_iff.mpr h)
  have deg := (X^p : RatFunc K).finrank_eq_max_natDegree
  rw [top,IntermediateField.finrank_top] at deg
  have eqn : (X : RatFunc K)^p=algebraMap K[X] (RatFunc K) (Polynomial.X^p) := by simp
  rw [eqn,num_algebraMap,denom_algebraMap,natDegree_X_pow,natDegree_one,Nat.max_zero] at deg
  exact (Fact.out : Nat.Prime p).one_lt.ne deg

private lemma all_powers {K E : Type*} [Field K] [Field E] [Algebra K E] (p : ℕ)
    [Fact p.Prime] [CharP E p] (g : Set E) (hg : adjoin K g = ⊤) (S : Subfield E)
    (hc : ∀ a : K, (algebraMap K E a)^p ∈ S) (hv : ∀ z ∈ g, z^p ∈ S) (z : E) : z^p ∈ S := by
  have hz : z ∈ adjoin K g := hg ▸ trivial
  induction hz using adjoin_induction with
  | mem x h => exact hv x h
  | algebraMap a => exact hc a
  | add a b _ _ ha hb => rw [add_pow_char]; exact S.add_mem ha hb
  | mul a b _ _ ha hb => rw [mul_pow]; exact S.mul_mem ha hb
  | inv a _ ha => rw [inv_pow]; exact S.inv_mem ha

set_option maxHeartbeats 1200000 in
-- Elaborating the two nested rational-function fields and their scalar towers exceeds the default.
/-- **Infinitely many intermediate fields in an inseparable rational function plane.**
For algebraically closed $k$ of prime characteristic $p$, write $E=k(X)(Y)$ and
$F=k(X^p,Y^p)$. Then $[E:F]=p^2$, but no single element generates $E/F$. The fields
$F(X+cY)$ indexed by $c\in k$ are all different and both steps of the tower through
each such field have degree $p$. In particular the set of intermediate fields is infinite.

Source: J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), version 5.10, Example 5.5, p. 63. -/
public theorem frobenius_plane_intermediate_field_pencil (k : Type*) [Field k] [IsAlgClosed k]
    (p : ℕ) [Fact p.Prime] [CharP k p] :
    let K := RatFunc k; let E := RatFunc K
    let x := algebraMap K E (X : K); let y : E := X
    let F := k⟮x^p,y^p⟯; let line := fun c : k => F⟮x+algebraMap k E c*y⟯
    finrank F E=p^2 ∧ (∀ z : E, z^p ∈ F ∧ F⟮z⟯ ≠ ⊤) ∧ Function.Injective line ∧
      (∀ c, finrank F (line c)=p ∧ finrank (line c) E=p) ∧ Infinite (IntermediateField F E) := by
  classical
  intro K E x y F line
  have ht : k⟮x,y⟯=⊤ := by
    let T := k⟮x,y⟯
    have coeff : ∀ a : K, algebraMap K E a ∈ T := by
      let U := T.comap (IsScalarTower.toAlgHom k K E)
      have eqU : U=⊤ := top_unique (RatFunc.adjoin_X (K := k) ▸ adjoin_simple_le_iff.mpr
        (show (X : K) ∈ U from mem_adjoin_pair_left k x y))
      intro a; exact (show a ∈ U from eqU ▸ trivial)
    let V : IntermediateField K E := { T.toSubfield with algebraMap_mem' := coeff }
    have eqV : V=⊤ := top_unique (RatFunc.adjoin_X (K := K) ▸ adjoin_simple_le_iff.mpr
      (show y ∈ V from mem_adjoin_pair_right k x y))
    apply top_unique; intro a _; exact (show a ∈ V from eqV ▸ trivial)
  have all (z : E) : z^p ∈ F := all_powers p _ ht F.toSubfield
    (fun a => F.pow_mem (F.algebraMap_mem a) p) (by
      intro t h; rcases h with e|e
      · rw [e]; exact mem_adjoin_pair_left _ _ _
      · rw [Set.mem_singleton_iff.mp e]; exact mem_adjoin_pair_right _ _ _) z
  let B := K⟮y^p⟯
  have yB : y ∉ B := coord_notin K p
  have FB : F ≤ B.restrictScalars k := by
    apply adjoin_le_iff.mpr; intro t ht; rcases ht with e|e
    · rw [e]; exact B.pow_mem (B.algebraMap_mem _) p
    · rw [Set.mem_singleton_iff.mp e]; exact mem_adjoin_simple_self _ _
  have nx : x ∉ F := by
    let R := (frobenius E p).fieldRange
    have cR (t : k) : algebraMap k E t ∈ R := by
      obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq t (Fact.out : Nat.Prime p).pos
      exact ⟨algebraMap k E a,by change (algebraMap k E a)^p=_; rw [←map_pow,ha]⟩
    let D : IntermediateField k E := { R with algebraMap_mem' := cR }
    have FD : F ≤ D := adjoin_le_iff.mpr (fun t ht => by
      rcases ht with e|e
      · exact ⟨x,e.symm⟩
      · exact ⟨y,(Set.mem_singleton_iff.mp e).symm⟩)
    intro h; obtain ⟨w,hw⟩ := FD h; change w^p=x at hw
    have int : IsIntegral K w := ⟨Polynomial.X^p-Polynomial.C (X : K),
      monic_X_pow_sub_C _ (Fact.out : Nat.Prime p).ne_zero,by simp [hw,x]⟩
    have hc : ∃ a, w=C a := by by_contra hn; exact (w.transcendental_of_ne_C hn) int.isAlgebraic
    obtain ⟨a,rfl⟩ := hc
    have ax : a^p=(X : K) := by
      apply (RatFunc.C_injective (K := K)); rw [map_pow]; exact hw
    let sub : IntermediateField k K := k⟮(X : K)^p⟯
    have hpow := all_powers p _ (RatFunc.adjoin_X (K := k)) sub.toSubfield
      (fun a => sub.pow_mem (sub.algebraMap_mem a) p)
      (by intro z hz; rw [Set.mem_singleton_iff.mp hz]
          exact mem_adjoin_simple_self k ((X : K)^p)) a
    rw [ax] at hpow; exact coord_notin k p hpow
  let M := F⟮x⟯
  have MB : M.restrictScalars k ≤ B.restrictScalars k := by
    rw [restrictScalars_adjoin_eq_sup]
    exact sup_le FB (adjoin_simple_le_iff.mpr (B.algebraMap_mem _))
  have ny : y ∉ M := fun h => yB (MB h)
  have xdim : finrank F M=p := adjp F p x (all _) nx
  have ydim : finrank M M⟮y⟯=p := adjp M p y (M.algebraMap_mem ⟨y^p,all y⟩) ny
  have mtop : M⟮y⟯=⊤ := by
    rw [←restrictScalars_eq_top_iff (K := F),adjoin_simple_adjoin_simple,
      ←restrictScalars_eq_top_iff (K := k),restrictScalars_adjoin_eq_sup,ht,sup_top_eq]
  rw [mtop,finrank_top'] at ydim
  have full : finrank F E=p^2 := by rw [←finrank_mul_finrank F M E,xdim,ydim,pow_two]
  have pos := (Fact.out : Nat.Prime p).one_lt
  have ns (z : E) : F⟮z⟯ ≠ ⊤ := by
    intro h
    by_cases hm : z ∈ F
    · have bot : F⟮z⟯=⊥ := adjoin_simple_eq_bot_iff.mpr ⟨⟨z,hm⟩,rfl⟩
      have H := congrArg (fun T : IntermediateField F E => finrank F T) (bot.symm.trans h)
      rw [IntermediateField.finrank_bot,finrank_top',full] at H; nlinarith
    · have H := adjp F p z (all _) hm; rw [h,finrank_top',full] at H; nlinarith
  let w := fun c : k => x+algebraMap k E c*y
  have wt (c : k) : w c ∉ F := by
    by_cases eq : c=0
    · simpa [w,eq] using nx
    · intro H; apply yB
      have hc : algebraMap k E c≠0 := (_root_.map_ne_zero (algebraMap k E)).mpr eq
      have hb : w c ∈ B := FB H
      have hcB : algebraMap k E c ∈ B := (B.restrictScalars k).algebraMap_mem _
      rw [show y=(w c-x)/algebraMap k E c by dsimp [w]; field_simp; ring]
      exact B.div_mem (B.sub_mem hb (B.algebraMap_mem _)) hcB
  have inject : Function.Injective line := by
    intro c d e; by_contra ne
    let T := line d
    have wc : w c ∈ T := by change w c ∈ line d; rw [←e]; exact mem_adjoin_simple_self _ _
    have wd : w d ∈ T := mem_adjoin_simple_self _ _
    have Cmem (a : k) : algebraMap k E a ∈ T := T.algebraMap_mem ⟨_,F.algebraMap_mem a⟩
    have coeff : algebraMap k E (c-d) ≠ 0 :=
      (_root_.map_ne_zero (algebraMap k E)).mpr (sub_ne_zero.mpr ne)
    have yy : y ∈ T := by
      rw [show y=(w c-w d)/algebraMap k E (c-d) by
        apply (eq_div_iff coeff).mpr; rw [map_sub]; dsimp [w]; ring]
      exact T.div_mem (T.sub_mem wc wd) (Cmem _)
    have xx : x ∈ T := by
      rw [show x=w d-algebraMap k E d*y by dsimp [w]; ring]
      exact T.sub_mem wd (T.mul_mem (Cmem _) yy)
    apply ns (w d); apply (restrictScalars_eq_top_iff (K := k)).mp; apply top_unique
    rw [←ht]; apply adjoin_le_iff.mpr; intro a ha; rcases ha with h|h
    · exact h ▸ xx
    · exact (Set.mem_singleton_iff.mp h) ▸ yy
  refine ⟨full,fun z => ⟨all z,ns z⟩,inject,fun c => ?_,Infinite.of_injective _ inject⟩
  have dc := adjp F p (w c) (all _) (wt c)
  have mul := finrank_mul_finrank F (line c) E
  change finrank F (line c)=p at dc; rw [dc,full,pow_two] at mul
  exact ⟨dc,Nat.eq_of_mul_eq_mul_left (by omega) mul⟩

end RatFunc
