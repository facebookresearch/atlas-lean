/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset Set

private def walk (s : ℝ) (step : ℕ → Bool) (e : ℝ) : ℕ → ℝ
  | 0 => s
  | j+1 => walk s step e j + if step j then e else -e

/-- **One slope bit per mesh interval gives a uniform cover of Lipschitz curves.**
Fix a positive mesh width $e$, a nonnegative integer $n$, and finitely many starting heights
indexed by a finite type $S$. All real 1-Lipschitz curves on $[0,ne]$ whose initial value is
within $e$ of one of these heights admit a sup-norm cover of radius $e$ with at most $|S|2^n$
centers. Each center starts at one of the given heights and, on each interval, follows a
straight segment of slope $+1$ or $-1$ that begins where the previous segment ends. The
assertion allows a globally defined target, but requires its Lipschitz bound only on the
displayed interval. The zero-interval case reduces to the initial-height cover.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §27.4, proof of Theorem 27.13, covering construction for (27.32), pp.
536–537, for 1-Lipschitz densities and starting heights on the grid of mesh $e$; the version
with any finite set of starting heights and any 1-Lipschitz curve is proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem lipschitz_lattice_cover {S : Type*} [Fintype S] (n : ℕ) (e : ℝ) (he : 0 < e)
    (start : S → ℝ) :
    ∃ path : (S × (Fin n → Bool)) → ℕ → ℝ → ℝ,
      Fintype.card (S × (Fin n → Bool)) = Fintype.card S * 2 ^ n ∧
      (∀ c, path c 0 0 = start c.1) ∧
      (∀ c (i : Fin n) h, path c i h = path c i 0 + if c.2 i then h else - h) ∧
      (∀ c (i : Fin n), path c i e = path c (i.val + 1) 0) ∧
      ∀ f : ℝ → ℝ, (∀ x ∈ Set.Icc 0 (n * e), ∀ y ∈ Set.Icc 0 (n * e), |f x - f y| ≤ |x - y|) →
        (∃ s, |f 0 - start s| ≤ e) → ∃ c, |f 0 - path c 0 0| ≤ e ∧
          ∀ i : Fin n, ∀ h ∈ Set.Icc 0 e, |f (i.val * e + h) - path c i h| ≤ e := by
  classical
  let bit := fun (b : Fin n → Bool) (j : ℕ) => if h : j<n then b ⟨j,h⟩ else false
  let path := fun (c : S × (Fin n → Bool)) (j : ℕ) (h : ℝ) => walk (start c.1) (bit c.2) e j+
    if bit c.2 j then h else -h
  have p0 c j : path c j 0=walk (start c.1) (bit c.2) e j := by dsimp [path]; split <;> ring
  refine ⟨path,by simp,fun c => by rw [p0]; rfl,fun c i h => ?_,fun c i => ?_,?_⟩
  · rw [p0]; simp [path,bit,i.isLt]
  · rw [p0]; rfl
  intro f lip init; obtain ⟨s,hs⟩ := init
  let greedy : ℕ → ℝ := fun j => Nat.rec (motive := fun _ => ℝ)
     (start s) (fun i x => x + if x≤f ((i+1:ℕ)*e) then e else -e) j
  let b : Fin n → Bool := fun i => if greedy i.val ≤ f (((i.val+1:ℕ):ℝ)*e) then true else false
  have link : ∀ j ≤ n, walk (start s) (bit b) e j=greedy j := by
    intro j; induction j with
    | zero => intro _; rfl
    | succ j ih => intro h; rw [walk,ih (by omega)]; simp [greedy,bit,b,show j<n by omega]
  have nodemem j (hj : j≤n) : (j:ℝ)*e ∈ Set.Icc 0 (n*e) :=
    ⟨mul_nonneg (Nat.cast_nonneg _) he.le,mul_le_mul_of_nonneg_right (by exact_mod_cast hj) he.le⟩
  have grid : ∀ j ≤ n, |f ((j:ℝ)*e)-greedy j| ≤ e := by
    intro j; induction j with
    | zero => intro _; simpa [greedy] using hs
    | succ j ih =>
      intro h; have h0 := abs_le.mp (ih (by omega : j≤n))
      have h1 := lip _ (nodemem (j+1) h) _ (nodemem j (by omega))
      rw [Nat.cast_add_one,add_mul,one_mul,add_sub_cancel_left,abs_of_pos he] at h1
      change |f ((j+1:ℕ)*e)-(greedy j + if greedy j≤f ((j+1:ℕ)*e) then e else -e)| ≤ e
      push_cast; rw [add_mul,one_mul]; split <;> rename_i t <;> apply abs_le.mpr <;> constructor <;>
        linarith [(abs_le.mp h1).1,(abs_le.mp h1).2,h0.1,h0.2]
  refine ⟨(s,b),by rw [p0]; exact hs,?_⟩; intro i h hh
  have ml := nodemem i.val i.isLt.le; have mr := nodemem (i.val+1) i.isLt
  have endr : ((i.val+1:ℕ):ℝ)*e=(i.val:ℝ)*e+e := by push_cast; ring
  have mid : (i.val:ℝ)*e+h ∈ Set.Icc 0 (n*e) :=
    ⟨by linarith [ml.1,hh.1],by linarith [mr.2,hh.2,endr]⟩
  have l := lip _ mid _ ml; have r := lip _ mr _ mid
  rw [add_sub_cancel_left,abs_of_nonneg hh.1] at l
  rw [endr,show (i.val:ℝ)*e+e-((i.val:ℝ)*e+h)=e-h by ring,abs_of_nonneg (sub_nonneg.mpr hh.2)] at r
  have a := grid i.val i.isLt.le; have z := grid (i.val+1) i.isLt
  change |f _-(walk (start s) (bit b) e i.val+if bit b i.val then h else -h)|≤e
  rw [link _ i.isLt.le]; simp only [bit,i.isLt,↓reduceDIte,b]
  change |f _-(greedy i.val + if greedy i.val ≤ f _ then e else -e)| ≤ e at z
  rw [endr] at z ⊢; by_cases side : greedy i.val ≤ f ((i.val:ℝ)*e+e) <;>
    simp only [side,↓reduceIte,Bool.false_eq_true] at z ⊢ <;>
    apply abs_le.mpr <;> constructor <;>
      linarith [(abs_le.mp a).1,(abs_le.mp a).2,(abs_le.mp z).1,(abs_le.mp z).2,
        (abs_le.mp l).1,(abs_le.mp l).2,(abs_le.mp r).1,(abs_le.mp r).2]

end InformationTheory
