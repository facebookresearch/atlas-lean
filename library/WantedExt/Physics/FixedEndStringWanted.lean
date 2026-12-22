/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.PNat.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Normal modes of a string with fixed ends -/

namespace WantedExt.Physics

open Set
open scoped ContDiff

/-- **Normal modes of a string with fixed ends.** Let $c,L>0$ be the wave speed and length,
$e_n(x)=\sin(n\pi x/L)$, and $\omega_n=n\pi c/L$ for positive integers $n$.
The wave equation $u_{tt}=c^2u_{xx}$ is imposed at every interior spatial point for all real
$t$; spatial derivatives on the interval use derivatives within $[0,L]$. A fixed-end solution
vanishes at both endpoints at all times, with its initial displacement and time derivative
specified on $[0,L]$.

1. If $X\in C^2[0,L]$, $T\in C^2(\mathbb R)$, and $X(x)T(t)$ is a nonzero fixed-end
   wave field, then $X$ is a nonzero multiple of some $e_n$ and $T''=-\omega_n^2T$.
   Equivalently in amplitude and phase, $T(t)=B\cos(\omega_n t+\varphi)$ for some $B\ne 0$.
2. For $N\ge1$, initial data $f=\sum_{n=1}^N a_n e_n$ and $g=\sum_{n=1}^N b_n e_n$
   give the $C^\infty$ fixed-end solution
   $\sum_{n=1}^N(a_n\cos(\omega_n t)+(b_n/\omega_n)\sin(\omega_n t))e_n(x)$.
3. If $f\in C^2[0,L]$ and $g\in C^1[0,L]$, with $f,f'',g$ vanishing at $0,L$, both
   admit odd $2L$-periodic extensions. For every such pair $F,G$, $F$ is $C^2$ and $G$ is
   $C^1$. The field $(F(x-ct)+F(x+ct))/2+(2c)^{-1}\int_{x-ct}^{x+ct}G(s)\,ds$
   is a $C^2$ fixed-end solution with data $f,g$. Writing $J(z)=\int_0^z G(s)\,ds$, its
   two travelling profiles $A=F/2-J/(2c)$ and $B=F/2+J/(2c)$ satisfy
   $A(e+s)=-B(e-s)$ about either end $e\in\{0,L\}$.

Source: Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, version 6.11,
[§4.7, separation of variables and Theorem 4.7.1](https://www.jirka.org/diffyqs/html/we_section.html),
for the mode ODEs and coefficients, and
[§§4.8.1–4.8.2, Eq. (4.17)](https://www.jirka.org/diffyqs/html/dalemb_section.html#dalemb_form),
for the travelling-wave formula and fixed ends. The source does not prove the stated
closed-interval regularity and extension theorem, the amplitude-phase restatement, or the
profile identity at both endpoints in this all-real-time formulation. No infinite-series
or uniqueness result is asserted. -/
public theorem_wanted fixedEndString_normalModes (c L : ℝ) (hc : 0 < c) (hL : 0 < L) :
    let I := Icc 0 L
    let strip := I ×ˢ (univ : Set ℝ)
    let e (n : ℕ+) (x : ℝ) := Real.sin ((n : ℝ) * Real.pi * x / L)
    let frequency (n : ℕ+) := (n : ℝ) * Real.pi * c / L
    let wave (u : ℝ → ℝ → ℝ) := ∀ x ∈ Ioo 0 L, ∀ t,
      iteratedDeriv 2 (u x) t = c ^ 2 * iteratedDerivWithin 2 (fun y => u y t) I x
    let ends (u : ℝ → ℝ → ℝ) := ∀ t, u 0 t = 0 ∧ u L t = 0
    let data (u : ℝ → ℝ → ℝ) (f g : ℝ → ℝ) := ∀ x ∈ I,
      u x 0 = f x ∧ deriv (u x) 0 = g x
    let ext (f F : ℝ → ℝ) := EqOn F f I ∧ Function.Odd F ∧ Function.Periodic F (2 * L)
    (∀ (X T : ℝ → ℝ), ContDiffOn ℝ 2 X I → ContDiff ℝ 2 T →
      (∃ x ∈ I, ∃ t, X x * T t ≠ 0) →
      wave (fun x t => X x * T t) → ends (fun x t => X x * T t) →
      ∃ (n : ℕ+) (a : ℝ), a ≠ 0 ∧ EqOn X (fun x => a * e n x) I ∧
        (∀ t, iteratedDeriv 2 T t = -((frequency n) ^ 2) * T t) ∧
        ∃ B φ : ℝ, B ≠ 0 ∧ ∀ t, T t = B * Real.cos (frequency n * t + φ)) ∧
    (∀ (N : ℕ+) (a b : Fin (N : ℕ) → ℝ) (f g : ℝ → ℝ),
      EqOn f (fun x => ∑ i : Fin (N : ℕ), a i * e i.val.succPNat x) I →
      EqOn g (fun x => ∑ i : Fin (N : ℕ), b i * e i.val.succPNat x) I →
      let u (x t : ℝ) := ∑ i : Fin (N : ℕ),
        let ωn := frequency i.val.succPNat
        (a i * Real.cos (ωn * t) + b i / ωn * Real.sin (ωn * t)) * e i.val.succPNat x
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => u p.1 p.2) strip ∧ wave u ∧ ends u ∧ data u f g) ∧
    ∀ (f g : ℝ → ℝ), ContDiffOn ℝ 2 f I → ContDiffOn ℝ 1 g I →
      f 0 = 0 → f L = 0 → iteratedDerivWithin 2 f I 0 = 0 →
      iteratedDerivWithin 2 f I L = 0 → g 0 = 0 → g L = 0 →
      (∃ F, ext f F) ∧ (∃ G, ext g G) ∧
      ∀ (F G : ℝ → ℝ), ext f F → ext g G →
        let u (x t : ℝ) := (F (x - c * t) + F (x + c * t)) / 2 +
          (1 / (2 * c)) * ∫ s in (x - c * t)..(x + c * t), G s
        let J (z : ℝ) := ∫ s in (0 : ℝ)..z, G s
        let A (z : ℝ) := F z / 2 - J z / (2 * c)
        let B (z : ℝ) := F z / 2 + J z / (2 * c)
        ContDiff ℝ 2 F ∧ ContDiff ℝ 1 G ∧
          ContDiffOn ℝ 2 (fun p : ℝ × ℝ => u p.1 p.2) strip ∧ wave u ∧ ends u ∧ data u f g ∧
          (∀ x ∈ I, ∀ t, u x t = A (x - c * t) + B (x + c * t)) ∧
          ∀ z ∈ ({0, L} : Set ℝ), ∀ s, A (z + s) = -B (z - s)

end WantedExt.Physics
