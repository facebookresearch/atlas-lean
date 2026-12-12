/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

private theorem clockGrid {U : Finset ℝ} (w : ℝ → ℝ) (n : ℕ) (size : U.card ≤ n + 1)
    (moment : ∀ k ≤ n, ∑ x ∈ U, w x * x ^ k = 0) (x : ℝ) (hx : x ∈ U) : w x = 0 := by
  classical
  let e : Fin (Fintype.card U) ≃ U := (Fintype.equivFin U).symm
  let grid := fun j => (e j).val
  have sum (i : Fin (Fintype.card U)) : ∑ j,w (grid j)*(grid j)^i.val=0 := by
    have b : Fintype.card U=U.card := Fintype.card_coe _
    have hi : i.val≤n := lt_of_lt_of_le i.isLt (b.le.trans size) |> Nat.le_of_lt_succ
    calc (∑ j,w (grid j)*(grid j)^i.val)=∑ j : U,w j.val*j.val^i.val :=
           e.sum_comp (fun v : U => w v.val*v.val^i.val)
         _=∑ j∈U,w j*j^i.val := by
           simpa only [Finset.univ_eq_attach] using (Finset.sum_attach U (fun x => w x*x^i.val))
         _=0 := moment _ hi
  have z := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
    (f := grid) (v := fun j => w (grid j)) (Subtype.val_injective.comp e.injective) sum
  simpa only [grid,e.apply_symm_apply,Pi.zero_apply] using congrFun z (e.symm ⟨x,hx⟩)

/-- **Consecutive occupied degrees identify a noise clock from finitely many stability readings.**
At each tick, independently across coordinates and ticks, retain each coordinate with
probability $r$ and otherwise independently resample it from its marginal. At tick $k$
degree $j$ contributes
$a_j(r^j)^k$ to stability. Each candidate has nonnegative degree masses on $0,\ldots,N$,
an interior retention and two neighboring occupied degrees. If readings agree at times
$0,\ldots,2N+1$, both clocks and all masses coincide. No degree-one mass is required.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 8.28, p. 214, expresses noise stability on a finite product
space using the weights of its Fourier degrees. Identification of an unknown per-tick retention
and its positive degree masses from finite time samples is proved here. -/
theorem harmonic_stability_clock (N : ℕ) (a b : Fin (N + 1) → ℝ) (r s : ℝ)
    (pr : r ∈ Set.Ioo (0 : ℝ) 1) (ps : s ∈ Set.Ioo (0 : ℝ) 1)
    (aa : ∃ i : Fin N, 0 < a i.castSucc ∧ 0 < a i.succ)
    (bb : ∃ i : Fin N, 0 < b i.castSucc ∧ 0 < b i.succ) :
    let y := fun (u : ℝ) (v : Fin (N+1) → ℝ) (k : ℕ) => ∑ j,v j*((u^j.val)^k)
    (∀ k≤2*N+1,y r a k=y s b k) ↔ r=s ∧ a=b := by
  classical
  intro y; constructor
  · intro obs
    let R := fun j : Fin (N+1) => r^j.val; let S := fun j : Fin (N+1) => s^j.val
    let U := univ.image R ∪ univ.image S
    let F := fun (u : Fin (N+1) → ℝ) (v : Fin (N+1) → ℝ) x => ∑ i,if u i=x then v i else 0
    have small : U.card≤(2*N+1)+1 := by
      calc U.card≤(univ.image R).card+(univ.image S).card := card_union_le ..
           _≤(univ : Finset (Fin (N+1))).card+(univ : Finset (Fin (N+1))).card :=
             Nat.add_le_add card_image_le card_image_le
           _=_ := by simp; omega
    have agg (u : Fin (N+1) → ℝ) v (incl : ∀ i,u i∈U) k : (∑ x∈U,F u v x*x^k)=∑ i,v i*(u i)^k := by
      dsimp only [F]; simp_rw [sum_mul]; rw [sum_comm]; apply sum_congr rfl; intro i _
      simp_rw [ite_mul,zero_mul]
      exact (sum_eq_single_of_mem (u i) (incl i) (by intro x _ ne; simp [ne.symm])).trans (by simp)
    have inR i : R i∈U := mem_union_left _ (mem_image_of_mem _ (mem_univ i))
    have inS i : S i∈U := mem_union_right _ (mem_image_of_mem _ (mem_univ i))
    have moment k (hk : k≤2*N+1) : ∑ x∈U,(F R a x-F S b x)*x^k=0 := by
      simp_rw [sub_mul,sum_sub_distrib,agg R a inR,agg S b inS]; exact sub_eq_zero.mpr (obs k hk)
    have mass x hx := sub_eq_zero.mp (clockGrid _ _ small moment x hx)
    have inj (t : ℝ) (pt : t∈Set.Ioo (0:ℝ) 1) :
        Function.Injective (fun j : Fin (N+1) => t^j.val) := by
      intro i j h; exact Fin.ext ((pow_right_strictAnti₀ pt.1 pt.2).injective h)
    have own u (hu : Function.Injective u) v (i : Fin (N+1)) : F u v (u i)=v i := by
      dsimp only [F]; simp only [hu.eq_iff]; simp
    have existsAt u v x (pos : F u v x≠0) : ∃ i,u i=x := by
      by_contra! no; apply pos; dsimp only [F]; apply sum_eq_zero; intro j _; simp [no j]
    have power t u (pt : t∈Set.Ioo (0:ℝ) 1) (pu : u∈Set.Ioo (0:ℝ) 1) (i : ℕ) (j k : ℕ)
        (lo : t^i=u^j) (hi : t^(i+1)=u^k) : t≤u := by
      have down : t^(i+1)<t^i := (pow_right_strictAnti₀ pt.1 pt.2) (by omega)
      rw [lo,hi] at down
      have jk : j<k := by
        by_contra! h; exact down.not_ge ((pow_right_strictAnti₀ pu.1 pu.2).antitone h)
      have step := (pow_right_strictAnti₀ pu.1 pu.2).antitone (show j+1≤k by omega)
      rw [←hi,pow_succ t,pow_succ u,←lo] at step
      exact (mul_le_mul_iff_right₀ (pow_pos pt.1 i)).mp step
    obtain ⟨i,pi,qi⟩ := aa; obtain ⟨j,pj,qj⟩ := bb
    have overlapR l (v : 0<a l) : ∃ m,S m=R l :=
      existsAt _ _ _ (by rw [←mass _ (inR l),own _ (inj r pr)]; exact v.ne')
    have overlapS l (v : 0<b l) : ∃ m,R m=S l :=
      existsAt _ _ _ (by rw [mass _ (inS l),own _ (inj s ps)]; exact v.ne')
    obtain ⟨g,hg⟩ := overlapR _ pi; obtain ⟨h,hh⟩ := overlapR _ qi
    obtain ⟨k,hk⟩ := overlapS _ pj; obtain ⟨l,hl⟩ := overlapS _ qj
    have rs := le_antisymm (power r s pr ps i.val g.val h.val hg.symm hh.symm)
      (power s r ps pr j.val k.val l.val hk.symm hl.symm)
    subst s; refine ⟨rfl,funext fun i => ?_⟩; have v := mass _ (inR i)
    change F R a (R i)=F R b (R i) at v; simpa only [own R (inj r pr)] using v
  · rintro ⟨rfl,rfl⟩; exact fun _ _ => rfl

end MathlibExt.Probability
