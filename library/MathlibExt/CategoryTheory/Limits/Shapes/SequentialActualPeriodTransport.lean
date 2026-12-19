/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialFiniteWordIntertwiner

/-!
# Actual kernel transport between proved periods of the same word

The original arbitrary-word tower can have more than one positive period.
Under actual zero of its homogeneous left limit, both finite-relation kernels
are the same original chosen middle limit. Their earned models therefore give
an actual kernel isomorphism preserving the original initial-pair inclusion.

Identity and cocycle laws follow from the constructed maps. Repeated multiples
of a finite word's period are proved periods by actual successor shifting.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe uR vM

namespace CategoryTheory.Limits.PeriodicGeneral

variable {R : Type uR} [Ring R]

/-- **Native kernel isomorphism between two actual periods.**
Let \(R\) be a ring, \(M,N\) modules, \(t:M\to M\), and \(w:\mathbb N\to\mathrm{Hom}_R(N,M)\).
For each length \(r\), set \(\rho_r(m,c)=(1-t^r)m-\sum_{i<r}t^i w_i(c)\). Take \(d,e>0\) with
actual periods \(w_{n+d}=w_n\), \(w_{n+e}=w_n\), and assume the actual homogeneous left limit of
\(t\) is zero. The original middle tower is \(B\); \(H_r:\lim B\cong\ker\rho_r\) is its
constructed model.

\[
T_{d,e}=H_eH_d^{-1}:\ker\rho_d\cong\ker\rho_e.
\]

Source: derived here. -/
def periodKernelIso (M N : ModuleCat.{vM} R) (t : M ⟶ M) (w : ℕ → (N ⟶ M))
    (d e : ℕ) (hd : 0 < d) (he : 0 < e)
    (hp : ∀ n, w (n + d) = w n) (hq : ∀ n, w (n + e) = w n)
    (hleft : IsZero (limit (PeriodTwo.leftTower M t))) :
    kernel (relation M N t w d) ≅ kernel (relation M N t w e) :=
  (limitNativeKernelIso M N t w d hd hp hleft).symm ≪≫
    limitNativeKernelIso M N t w e he hq hleft

/-- **Period transport preserves the actual pair inclusion.**
Let \(R\) be a ring, \(M,N\) modules, \(t:M\to M\), and \(w:\mathbb N\to\mathrm{Hom}_R(N,M)\).
For each length \(r\), set \(\rho_r(m,c)=(1-t^r)m-\sum_{i<r}t^i w_i(c)\). Take \(d,e>0\) with
actual periods \(w_{n+d}=w_n\), \(w_{n+e}=w_n\), and assume the actual homogeneous left limit of
\(t\) is zero. The original middle tower is \(B\); \(H_r:\lim B\cong\ker\rho_r\) is its
constructed model. Write \(\iota_r:\ker\rho_r\to M\times N\) for the actual kernel inclusion.

\[
\iota_e\circ T_{d,e}.\mathrm{hom}=\iota_d.
\]

Source: derived here. -/
@[reassoc]
theorem periodKernelIso_hom_ι (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w : ℕ → (N ⟶ M)) (d e : ℕ) (hd : 0 < d) (he : 0 < e)
    (hp : ∀ n, w (n + d) = w n) (hq : ∀ n, w (n + e) = w n)
    (hleft : IsZero (limit (PeriodTwo.leftTower M t))) :
    (periodKernelIso M N t w d e hd he hp hq hleft).hom ≫ kernel.ι (relation M N t w e) =
      kernel.ι (relation M N t w d) := by
  change ((limitNativeKernelIso M N t w d hd hp hleft).inv ≫
    (limitNativeKernelIso M N t w e he hq hleft).hom) ≫ _ = _
  rw [Category.assoc, limitNativeKernelIso_hom_ι,
    ← limitNativeKernelIso_hom_ι M N t w d hd hp hleft,
    ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- **The original chosen-limit map is fixed by period transport.**
Let \(R\) be a ring, \(M,N\) modules, \(t:M\to M\), and \(w:\mathbb N\to\mathrm{Hom}_R(N,M)\).
For each length \(r\), set \(\rho_r(m,c)=(1-t^r)m-\sum_{i<r}t^i w_i(c)\). Take \(d,e>0\) with
actual periods \(w_{n+d}=w_n\), \(w_{n+e}=w_n\), and assume the actual homogeneous left limit of
\(t\) is zero. The original middle tower is \(B\); \(H_r:\lim B\cong\ker\rho_r\) is its
constructed model.

\[
H_e^{-1}\circ T_{d,e}.\mathrm{hom}=H_d^{-1}.
\]

Source: derived here. -/
theorem periodKernelIso_hom_limit (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w : ℕ → (N ⟶ M)) (d e : ℕ) (hd : 0 < d) (he : 0 < e)
    (hp : ∀ n, w (n + d) = w n) (hq : ∀ n, w (n + e) = w n)
    (hleft : IsZero (limit (PeriodTwo.leftTower M t))) :
    (periodKernelIso M N t w d e hd he hp hq hleft).hom ≫
      (limitNativeKernelIso M N t w e he hq hleft).inv =
        (limitNativeKernelIso M N t w d hd hp hleft).inv := by
  change ((limitNativeKernelIso M N t w d hd hp hleft).inv ≫
    (limitNativeKernelIso M N t w e he hq hleft).hom) ≫ _ = _
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- **Identity period transport.**
Let \(R\) be a ring, \(M,N\) modules, \(t:M\to M\), and \(w:\mathbb N\to\mathrm{Hom}_R(N,M)\).
For each length \(r\), set \(\rho_r(m,c)=(1-t^r)m-\sum_{i<r}t^i w_i(c)\). Take \(d>0\), the
actual period \(w_{n+d}=w_n\), and zero of the actual homogeneous left limit. Use the same
constructed model in both directions.

\[
T_{d,d}=\mathrm{id}_{\ker\rho_d}.
\]

Source: derived here. -/
@[simp]
theorem periodKernelIso_self (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w : ℕ → (N ⟶ M)) (d : ℕ) (hd : 0 < d) (hp : ∀ n, w (n + d) = w n)
    (hleft : IsZero (limit (PeriodTwo.leftTower M t))) :
    periodKernelIso M N t w d d hd hd hp hp hleft = Iso.refl _ := by
  apply Iso.ext
  exact (limitNativeKernelIso M N t w d hd hp hleft).inv_hom_id

/-- **Cocycle of actual period transports.**
Let \(R\) be a ring, \(M,N\) modules, \(t:M\to M\), and \(w:\mathbb N\to\mathrm{Hom}_R(N,M)\).
For each length \(r\), set \(\rho_r(m,c)=(1-t^r)m-\sum_{i<r}t^i w_i(c)\). Take \(d,e,f>0\), all
three actual word periods, and zero of the actual homogeneous left limit. Each \(H_r\) is the
constructed model of the same original middle tower.

\[
T_{e,f}\circ T_{d,e}=T_{d,f}.
\]

Source: derived here. -/
theorem periodKernelIso_cocycle (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w : ℕ → (N ⟶ M)) (d e f : ℕ) (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (hp : ∀ n, w (n + d) = w n) (hq : ∀ n, w (n + e) = w n)
    (hr : ∀ n, w (n + f) = w n)
    (hleft : IsZero (limit (PeriodTwo.leftTower M t))) :
    periodKernelIso M N t w d e hd he hp hq hleft ≪≫
      periodKernelIso M N t w e f he hf hq hr hleft =
        periodKernelIso M N t w d f hd hf hp hr hleft := by
  apply Iso.ext
  change ((limitNativeKernelIso M N t w d hd hp hleft).inv ≫
    (limitNativeKernelIso M N t w e he hq hleft).hom) ≫
      ((limitNativeKernelIso M N t w e he hq hleft).inv ≫
        (limitNativeKernelIso M N t w f hf hr hleft).hom) = _
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- **Actual repeated periods of the same word.**
Let \(R\) be a ring, \(M,N\) modules, and \(w:\mathbb N\to\mathrm{Hom}_R(N,M)\). For
\(d,k,n\in\mathbb N\), assume only the actual period \(w_{n+d}=w_n\) for all indices; no
positivity or left-limit premise is required.

\[
w_{n+dk}=w_n.
\]

Source: derived here. -/
theorem word_period_mul {M N : ModuleCat.{vM} R} (w : ℕ → (N ⟶ M))
    (d : ℕ) (hp : ∀ n, w (n + d) = w n) (k n : ℕ) : w (n + d * k) = w n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, hp]
    exact ih

/-- **Actual positive-period refinement for an original finite word.**
Let \(R\) be a ring, \(M,N\) modules, \(t:M\to M\), and \(w:\mathbb N\to\mathrm{Hom}_R(N,M)\).
For each length \(r\), set \(\rho_r(m,c)=(1-t^r)m-\sum_{i<r}t^i w_i(c)\). Take \(d,k>0\), a
finite word \(v:\mathrm{Fin}(d)\to\mathrm{Hom}_R(N,M)\), and its actual cyclic extension
\(w_n=v_{n\bmod d}\). Assume zero of the actual homogeneous left limit; repeated shifting proves
period \(dk\).

\[
T_{d,dk}:\ker\rho_d\cong\ker\rho_{dk}.
\]

Source: derived here. -/
def finiteWordRepeatedPeriodKernelIso (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (d : ℕ) (hd : 0 < d) (w : Fin d → (N ⟶ M)) (k : ℕ) (hk : 0 < k)
    (hleft : IsZero (limit (PeriodTwo.leftTower M t))) :
    kernel (relation M N t (cyclicWord hd w) d) ≅
      kernel (relation M N t (cyclicWord hd w) (d * k)) :=
  periodKernelIso M N t (cyclicWord hd w) d (d * k) hd (Nat.mul_pos hd hk)
    (cyclicWord_period hd w) (word_period_mul _ d (cyclicWord_period hd w) k) hleft

/-- **Refinement fixes the actual initial-pair inclusion.**
Let \(R\) be a ring, \(M,N\) modules, \(t:M\to M\), and \(w:\mathbb N\to\mathrm{Hom}_R(N,M)\).
For each length \(r\), set \(\rho_r(m,c)=(1-t^r)m-\sum_{i<r}t^i w_i(c)\). Take \(d,k>0\), the
cyclic extension \(w_n=v_{n\bmod d}\) of an actual finite word \(v\), and zero of the actual
homogeneous left limit. Let \(\iota_r\) be each native kernel inclusion.

\[
\iota_{dk}\circ T_{d,dk}.\mathrm{hom}=\iota_d.
\]

Source: derived here. -/
@[reassoc]
theorem finiteWordRepeatedPeriodKernelIso_hom_ι (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (d : ℕ) (hd : 0 < d) (w : Fin d → (N ⟶ M)) (k : ℕ) (hk : 0 < k)
    (hleft : IsZero (limit (PeriodTwo.leftTower M t))) :
    (finiteWordRepeatedPeriodKernelIso M N t d hd w k hk hleft).hom ≫
      kernel.ι (relation M N t (cyclicWord hd w) (d * k)) =
        kernel.ι (relation M N t (cyclicWord hd w) d) :=
  periodKernelIso_hom_ι M N t _ d (d * k) hd (Nat.mul_pos hd hk)
    (cyclicWord_period hd w) (word_period_mul _ d (cyclicWord_period hd w) k) hleft

end CategoryTheory.Limits.PeriodicGeneral
