/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Ramanujan.Chudnovsky.FixedPoint
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# The 2-jet of the correspondence at the fixed point

Near `τ*` the degree-41 correspondence is the graph of an analytic `Ĵ` with
`j(41 z) = Ĵ(j(z))`. Its first two derivatives at `J0` are computed exactly from the implicit
function `v = φ(u)` of `P(u, v) = 0` at `(U*, V*) = (-u₀, -v₀)` (`φ' = -P_u/P_v`,
`φ'' = -(P_uu + 2 P_uv φ' + P_vv φ'²)/P_v`) and `R(w) = (w¹² - 16)³/w¹²`:
`Ĵ' = R'(V*) φ'/R'(U*)`, `Ĵ'' = (R''(V*) φ'² + R'(V*) φ'' - Ĵ' R''(U*))/R'(U*)²`, all in the
field `ℚ(u₀, √-163)` of degree 6 (the splitting field of `cubic`; its discriminant is
`-2² · 11² · 163`).

## Proof

`j` has a nonzero derivative at `τ*`, so it has an analytic local inverse `g` there, and
`Ĵ = j(41 g)`. Its first derivative comes from the modular transformation of
`j' = -2πi j E₆/E₄` under `τ* = γ τ'` and `41 τ* = τ' + 40`: `Ĵ'(J₀) = 41/τ'²`.

For the second derivative, the curves `a = 𝔣(g)²`, `b = 𝔣(41 g)²` satisfy three polynomial
identities near `J₀`: `G(a, J) = 0` and `G(b, Ĵ) = 0` with `G(w, J) = (w¹² - 16)³ - J w¹²`
(Weber's identity), and `P(a, b) = 0` (Guillera's modular equation). Differentiating them twice
gives a triangular linear system for the jets of `a`, `b`, `Ĵ` whose coefficients are values of
polynomials at `(U*, V*)`. These values, the solution of the system and the final identity
`J₀ Ĵ'' = K (Ĵ' - 1) Ĵ'`, `K = 2/3 - s₂/6 + J₀/(2(J₀ - 1728))`, are computed exactly in
`ℚ(U*, V*)` and checked by the kernel. No branch of a square root is chosen in this
computation: the value `Ĵ'(J₀) = 41/τ'²` fixes `√-163` in terms of `(U*, V*)`.
-/

@[expose] public section

namespace MathlibExt.Analysis.Ramanujan.Chudnovsky

open Complex Filter MathlibExt.Analysis.Ramanujan.ReciprocalPi1103
open scoped Real Topology

noncomputable section

/-- The second derivative of the correspondence at `J0`:
$\hat J'' = 41 (82 - \tau') \bigl(2/3 - s_2/6 + J_0/(2(J_0 - 1728))\bigr)/(\tau'^4 J_0)$. -/
def jhat2 : ℂ :=
  41 * (82 - tauP) * (2 / 3 - (s2 : ℂ) / 6 + J0 / (2 * (J0 - 1728))) / (tauP ^ 4 * J0)

/-! ### Exact arithmetic in the splitting field of the cubic

An element of `ℚ(U, V)`, where `U = -u₀` and `V = -v₀` are two distinct roots of
`x³ + 4x² + 28x - 2` (the cubic `cubic(-x)`), is stored as `A + B V` with `A, B` polynomials of
degree `≤ 2` in `U`. Multiplication reduces with `U³ = -4U² - 28U + 2` and
`V² = -(U + 4) V - (U² + 4U + 28)`. All computations below are checked by the kernel. -/

namespace BranchJets

/- `c0 + c1 U + c2 U²`. -/
private structure P3 (α : Type) where
  c0 : α
  c1 : α
  c2 : α
deriving DecidableEq

/- `a + b V`. -/
private structure Q6 (α : Type) where
  a : P3 α
  b : P3 α
deriving DecidableEq

section Ops

variable {α : Type} [CommRing α]

private def P3.add (p q : P3 α) : P3 α := ⟨p.c0 + q.c0, p.c1 + q.c1, p.c2 + q.c2⟩

private def P3.neg (p : P3 α) : P3 α := ⟨-p.c0, -p.c1, -p.c2⟩

private def P3.mul (p q : P3 α) : P3 α :=
  ⟨p.c0 * q.c0 + 2 * (p.c1 * q.c2 + p.c2 * q.c1) - 8 * (p.c2 * q.c2),
    p.c0 * q.c1 + p.c1 * q.c0 - 28 * (p.c1 * q.c2 + p.c2 * q.c1) + 114 * (p.c2 * q.c2),
    p.c0 * q.c2 + p.c1 * q.c1 + p.c2 * q.c0 - 4 * (p.c1 * q.c2 + p.c2 * q.c1) -
      12 * (p.c2 * q.c2)⟩

private def P3.C (c : α) : P3 α := ⟨c, 0, 0⟩

/- `V² = S V + T`. -/
private def P3.S : P3 α := ⟨-4, -1, 0⟩

private def P3.T : P3 α := ⟨-28, -4, -1⟩

private def Q6.add (x y : Q6 α) : Q6 α := ⟨x.a.add y.a, x.b.add y.b⟩

private def Q6.neg (x : Q6 α) : Q6 α := ⟨x.a.neg, x.b.neg⟩

private def Q6.sub (x y : Q6 α) : Q6 α := x.add y.neg

private def Q6.mul (x y : Q6 α) : Q6 α :=
  ⟨(x.a.mul y.a).add (P3.T.mul (x.b.mul y.b)),
    ((x.a.mul y.b).add (x.b.mul y.a)).add (P3.S.mul (x.b.mul y.b))⟩

private def Q6.C (c : α) : Q6 α := ⟨P3.C c, P3.C 0⟩

private def Q6.pw (x : Q6 α) : ℕ → Q6 α
  | 0 => Q6.C 1
  | n + 1 => (x.pw n).mul x

/- Evaluation of a monomial list, mirroring `PolyCert.evalM`. -/
private def Q6.evalL (L : List PolyCert.Mono) (x y : Q6 α) : Q6 α :=
  L.foldr (fun m acc => (((Q6.C (m.1 : α)).mul (x.pw m.2.1)).mul (y.pw m.2.2)).add acc) (Q6.C 0)

private def P3.map {β : Type} [CommRing β] (g : α →+* β) (p : P3 α) : P3 β :=
  ⟨g p.c0, g p.c1, g p.c2⟩

private def Q6.map {β : Type} [CommRing β] (g : α →+* β) (x : Q6 α) : Q6 β :=
  ⟨x.a.map g, x.b.map g⟩

end Ops

section Inv

variable {α : Type} [Field α]

/- The inverse through the adjugate of the multiplication matrix (correct when the result is
checked by multiplication). -/
private def P3.inv (p : P3 α) : P3 α :=
  let m1 := p.mul ⟨0, 1, 0⟩
  let m2 := p.mul ⟨0, 0, 1⟩
  let k0 := m1.c1 * m2.c2 - m2.c1 * m1.c2
  let k1 := m2.c1 * p.c2 - p.c1 * m2.c2
  let k2 := p.c1 * m1.c2 - m1.c1 * p.c2
  let det := p.c0 * k0 + m1.c0 * k1 + m2.c0 * k2
  ⟨k0 / det, k1 / det, k2 / det⟩

/- The inverse through the conjugate `A + B S - B V`. -/
private def Q6.inv (x : Q6 α) : Q6 α :=
  let c := x.a.add (x.b.mul P3.S)
  let n := (x.a.mul c).add ((x.b.mul x.b).mul P3.T).neg
  ⟨c.mul n.inv, (x.b.mul n.inv).neg⟩

end Inv

section Eval

variable {α : Type} [CommRing α] (f : α →+* ℂ) {u v : ℂ}

private def P3.ev (u : ℂ) (p : P3 α) : ℂ := f p.c0 + f p.c1 * u + f p.c2 * u ^ 2

private def Q6.ev (u v : ℂ) (x : Q6 α) : ℂ := x.a.ev f u + x.b.ev f u * v

private theorem P3.ev_add (p q : P3 α) : (p.add q).ev f u = p.ev f u + q.ev f u := by
  simp only [P3.add, P3.ev, map_add]; ring

private theorem P3.ev_neg (p : P3 α) : p.neg.ev f u = -p.ev f u := by
  simp only [P3.neg, P3.ev, map_neg]; ring

private theorem P3.ev_mul (hu : u ^ 3 = -4 * u ^ 2 - 28 * u + 2) (p q : P3 α) :
    (p.mul q).ev f u = p.ev f u * q.ev f u := by
  simp only [P3.mul, P3.ev, map_add, map_sub, map_mul, map_ofNat]
  linear_combination
    (-(f p.c2 * f q.c2 * u + (f p.c1 * f q.c2 + f p.c2 * f q.c1) - 4 * (f p.c2 * f q.c2))) * hu

private theorem Q6.ev_add (x y : Q6 α) : (x.add y).ev f u v = x.ev f u v + y.ev f u v := by
  simp only [Q6.add, Q6.ev, P3.ev_add]; ring

private theorem Q6.ev_neg (x : Q6 α) : x.neg.ev f u v = -x.ev f u v := by
  simp only [Q6.neg, Q6.ev, P3.ev_neg]; ring

private theorem Q6.ev_sub (x y : Q6 α) : (x.sub y).ev f u v = x.ev f u v - y.ev f u v := by
  simp only [Q6.sub, Q6.ev_add, Q6.ev_neg]; ring

private theorem Q6.ev_mul (hu : u ^ 3 = -4 * u ^ 2 - 28 * u + 2)
    (hv : v ^ 2 = -(u + 4) * v - (u ^ 2 + 4 * u + 28)) (x y : Q6 α) :
    (x.mul y).ev f u v = x.ev f u v * y.ev f u v := by
  have hS : (P3.S : P3 α).ev f u = -4 - u := by simp [P3.S, P3.ev, map_ofNat]; ring
  have hT : (P3.T : P3 α).ev f u = -28 - 4 * u - u ^ 2 := by simp [P3.T, P3.ev, map_ofNat]; ring
  simp only [Q6.mul, Q6.ev, P3.ev_add, P3.ev_mul f hu, hS, hT]
  linear_combination (-(x.b.ev f u * y.b.ev f u)) * hv

private theorem Q6.ev_C (c : α) : (Q6.C c).ev f u v = f c := by
  simp [Q6.C, Q6.ev, P3.C, P3.ev]

private theorem Q6.ev_pw (hu : u ^ 3 = -4 * u ^ 2 - 28 * u + 2)
    (hv : v ^ 2 = -(u + 4) * v - (u ^ 2 + 4 * u + 28)) (x : Q6 α) (n : ℕ) :
    (x.pw n).ev f u v = x.ev f u v ^ n := by
  induction n with
  | zero => simp [Q6.pw, Q6.ev_C]
  | succ n ih => rw [Q6.pw, Q6.ev_mul f hu hv, ih, pow_succ]

private theorem Q6.ev_evalL (hu : u ^ 3 = -4 * u ^ 2 - 28 * u + 2)
    (hv : v ^ 2 = -(u + 4) * v - (u ^ 2 + 4 * u + 28)) (L : List PolyCert.Mono) (x y : Q6 α) :
    (Q6.evalL L x y).ev f u v = PolyCert.evalM L (x.ev f u v) (y.ev f u v) := by
  induction L with
  | nil => simp [Q6.evalL, Q6.ev_C, PolyCert.evalM]
  | cons m L ih =>
    have h : Q6.evalL (m :: L) x y =
        (((Q6.C (m.1 : α)).mul (x.pw m.2.1)).mul (y.pw m.2.2)).add (Q6.evalL L x y) := rfl
    rw [h, PolyCert.evalM_cons, Q6.ev_add, ← ih, Q6.ev_mul f hu hv, Q6.ev_mul f hu hv,
      Q6.ev_C, Q6.ev_pw f hu hv, Q6.ev_pw f hu hv, map_intCast]

private theorem Q6.ev_map {β : Type} [CommRing β] (g : β →+* α) (x : Q6 β) :
    (x.map g).ev f u v = x.ev (f.comp g) u v := by
  simp [Q6.map, P3.map, Q6.ev, P3.ev]

end Eval

/- The generators `U` and `V`. -/
private def X : Q6 ℤ := ⟨⟨0, 1, 0⟩, P3.C 0⟩

private def Y : Q6 ℤ := ⟨P3.C 0, P3.C 1⟩

/- `G(w, J) = (w¹² - 16)³ - J w¹²`, so that `G(𝔣², j) = 0` is Weber's identity. -/
private def Gmonos : List PolyCert.Mono :=
  [(1, 36, 0), (-48, 24, 0), (768, 12, 0), (-4096, 0, 0), (-1, 12, 1)]

private def zJ0 : Q6 ℤ := Q6.C (-640320 ^ 3)

/- Values at `(U, V)` and at `(U, J0)`, `(V, J0)`. -/
private def q (z : Q6 ℤ) : Q6 ℚ := z.map (Int.castRingHom ℚ)

private def pU : Q6 ℚ := q (Q6.evalL (PolyCert.dU Pmonos) X Y)
private def pV : Q6 ℚ := q (Q6.evalL (PolyCert.dV Pmonos) X Y)
private def pUU : Q6 ℚ := q (Q6.evalL (PolyCert.dU (PolyCert.dU Pmonos)) X Y)
private def pVU : Q6 ℚ := q (Q6.evalL (PolyCert.dV (PolyCert.dU Pmonos)) X Y)
private def pUV : Q6 ℚ := q (Q6.evalL (PolyCert.dU (PolyCert.dV Pmonos)) X Y)
private def pVV : Q6 ℚ := q (Q6.evalL (PolyCert.dV (PolyCert.dV Pmonos)) X Y)

private def gU (w : Q6 ℤ) : Q6 ℚ := q (Q6.evalL (PolyCert.dU Gmonos) w zJ0)
private def gV (w : Q6 ℤ) : Q6 ℚ := q (Q6.evalL (PolyCert.dV Gmonos) w zJ0)
private def gUU (w : Q6 ℤ) : Q6 ℚ := q (Q6.evalL (PolyCert.dU (PolyCert.dU Gmonos)) w zJ0)
private def gVU (w : Q6 ℤ) : Q6 ℚ := q (Q6.evalL (PolyCert.dV (PolyCert.dU Gmonos)) w zJ0)
private def gUV (w : Q6 ℤ) : Q6 ℚ := q (Q6.evalL (PolyCert.dU (PolyCert.dV Gmonos)) w zJ0)
private def gVV (w : Q6 ℤ) : Q6 ℚ := q (Q6.evalL (PolyCert.dV (PolyCert.dV Gmonos)) w zJ0)

/- The jets, solved from the differentiated identities. -/
private def a1 : Q6 ℚ := ((gV X).neg).mul (gU X).inv
private def a2 : Q6 ℚ :=
  (((gUU X).mul a1).add (gVU X) |>.mul a1 |>.add (((gUV X).mul a1).add (gVV X))).neg.mul
    (gU X).inv
private def b1 : Q6 ℚ := (pU.mul a1).neg.mul pV.inv
private def b2 : Q6 ℚ :=
  ((((pUU.mul a1).add (pVU.mul b1)).mul a1).add (pU.mul a2) |>.add
    (((pUV.mul a1).add (pVV.mul b1)).mul b1)).neg.mul pV.inv
private def j1 : Q6 ℚ := ((gU Y).mul b1).neg.mul (gV Y).inv
private def j2 : Q6 ℚ :=
  (((((gUU Y).mul b1).add ((gVU Y).mul j1)).mul b1).add ((gU Y).mul b2)).add
    ((((gUV Y).mul b1).add ((gVV Y).mul j1)).mul j1) |>.neg.mul (gV Y).inv

/- `K = 2/3 - s₂/6 + J₀/(2(J₀ - 1728))`. -/
private def Kq : ℚ := 2 / 3 - (1 - 6 * 13591409 / 545140134) / 6 +
  (-640320 ^ 3) / (2 * (-640320 ^ 3 - 1728))

private theorem certificate :
    ((gU X).mul a1 = (gV X).neg ∧
      (gU X).mul a2 = (((gUU X).mul a1).add (gVU X) |>.mul a1 |>.add
        (((gUV X).mul a1).add (gVV X))).neg ∧
      pV.mul pV.inv = Q6.C 1 ∧
      (gV Y).mul (gV Y).inv = Q6.C 1 ∧
      (q zJ0).mul j2 = ((Q6.C Kq).mul (j1.sub (Q6.C 1))).mul j1) := by
  decide +kernel


/-! ### Second-order jets of polynomial identities along analytic curves -/

/- The chain rule for a monomial list along a complex curve. -/
private theorem hasDerivAt_evalM_comp (L : List PolyCert.Mono) {f g : ℂ → ℂ} {f' g' x : ℂ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun s => PolyCert.evalM L (f s) (g s))
      (PolyCert.evalM (PolyCert.dU L) (f x) (g x) * f' +
        PolyCert.evalM (PolyCert.dV L) (f x) (g x) * g') x := by
  induction L with
  | nil => simpa [PolyCert.evalM, PolyCert.dU, PolyCert.dV] using hasDerivAt_const x (0 : ℂ)
  | cons m L ih =>
    obtain ⟨c, i, j⟩ := m
    have h1 : HasDerivAt (fun s => (c : ℂ) * f s ^ i * g s ^ j)
        ((c : ℂ) * (i * f x ^ (i - 1) * f') * g x ^ j +
          (c : ℂ) * f x ^ i * (j * g x ^ (j - 1) * g')) x :=
      ((hf.fun_pow i).const_mul (c : ℂ)).mul (hg.fun_pow j)
    have hfun : (fun s => PolyCert.evalM ((c, i, j) :: L) (f s) (g s)) =
        (fun s => (c : ℂ) * f s ^ i * g s ^ j) + fun s => PolyCert.evalM L (f s) (g s) := by
      funext s; simp [PolyCert.evalM_cons]
    rw [hfun]
    convert h1.add ih using 1
    have hU : PolyCert.dU ((c, i, j) :: L) = (c * i, i - 1, j) :: PolyCert.dU L := rfl
    have hV : PolyCert.dV ((c, i, j) :: L) = (c * j, i, j - 1) :: PolyCert.dV L := rfl
    rw [hU, hV, PolyCert.evalM_cons, PolyCert.evalM_cons]
    push_cast
    ring

/- Differentiating a polynomial identity `L(f, g) = 0` twice along analytic curves. -/
private theorem jet2 (L : List PolyCert.Mono) {f g : ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℂ f x)
    (hg : AnalyticAt ℂ g x) (h : ∀ᶠ s in 𝓝 x, PolyCert.evalM L (f s) (g s) = 0) :
    PolyCert.evalM (PolyCert.dU L) (f x) (g x) * deriv f x +
        PolyCert.evalM (PolyCert.dV L) (f x) (g x) * deriv g x = 0 ∧
      (PolyCert.evalM (PolyCert.dU (PolyCert.dU L)) (f x) (g x) * deriv f x +
          PolyCert.evalM (PolyCert.dV (PolyCert.dU L)) (f x) (g x) * deriv g x) * deriv f x +
        PolyCert.evalM (PolyCert.dU L) (f x) (g x) * deriv (deriv f) x +
        ((PolyCert.evalM (PolyCert.dU (PolyCert.dV L)) (f x) (g x) * deriv f x +
          PolyCert.evalM (PolyCert.dV (PolyCert.dV L)) (f x) (g x) * deriv g x) * deriv g x +
        PolyCert.evalM (PolyCert.dV L) (f x) (g x) * deriv (deriv g) x) = 0 := by
  set F1 : ℂ → ℂ := fun s => PolyCert.evalM (PolyCert.dU L) (f s) (g s) * deriv f s +
    PolyCert.evalM (PolyCert.dV L) (f s) (g s) * deriv g s with hF1def
  have hev : ∀ᶠ s in 𝓝 x, HasDerivAt (fun s => PolyCert.evalM L (f s) (g s)) (F1 s) s := by
    filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with s hfs hgs
    exact hasDerivAt_evalM_comp L hfs.differentiableAt.hasDerivAt hgs.differentiableAt.hasDerivAt
  have hF1 : F1 =ᶠ[𝓝 x] fun _ => 0 := by
    have hd : deriv (fun s => PolyCert.evalM L (f s) (g s)) =ᶠ[𝓝 x] deriv (fun _ => (0 : ℂ)) :=
      Filter.EventuallyEq.deriv h
    filter_upwards [hev, hd] with s hs hds
    rw [← hs.deriv, hds]
    simp
  have hD : HasDerivAt F1
      ((PolyCert.evalM (PolyCert.dU (PolyCert.dU L)) (f x) (g x) * deriv f x +
          PolyCert.evalM (PolyCert.dV (PolyCert.dU L)) (f x) (g x) * deriv g x) * deriv f x +
        PolyCert.evalM (PolyCert.dU L) (f x) (g x) * deriv (deriv f) x +
        ((PolyCert.evalM (PolyCert.dU (PolyCert.dV L)) (f x) (g x) * deriv f x +
          PolyCert.evalM (PolyCert.dV (PolyCert.dV L)) (f x) (g x) * deriv g x) * deriv g x +
        PolyCert.evalM (PolyCert.dV L) (f x) (g x) * deriv (deriv g) x)) x := by
    have hf1 := hf.differentiableAt.hasDerivAt
    have hg1 := hg.differentiableAt.hasDerivAt
    have hf2 := hf.deriv.differentiableAt.hasDerivAt
    have hg2 := hg.deriv.differentiableAt.hasDerivAt
    exact ((hasDerivAt_evalM_comp (PolyCert.dU L) hf1 hg1).mul hf2).add
      ((hasDerivAt_evalM_comp (PolyCert.dV L) hf1 hg1).mul hg2)
  refine ⟨hF1.eq_of_nhds, ?_⟩
  rw [← hD.deriv, hF1.deriv_eq]
  simp

/-! ### Facts at the fixed point -/

private theorem isOpen_upperSet : IsOpen upperSet := isOpen_lt continuous_const continuous_im

private theorem evalM_Gmonos (w J : ℂ) :
    PolyCert.evalM Gmonos w J = (w ^ 12 - 16) ^ 3 - J * w ^ 12 := by
  simp [Gmonos, PolyCert.evalM]; ring

/- Weber's identity as `G(𝔣(z)², j(z)) = 0`. -/
private theorem evalM_Gmonos_weberF {z J : ℂ} (hz : 0 < z.im) (hJ : kleinJ z = J) :
    PolyCert.evalM Gmonos (weberF z ^ 2) J = 0 := by
  rw [evalM_Gmonos, ← hJ]
  linear_combination weber_identity hz

private theorem cubic_rel {x : ℂ} (h : cubic (-x) = 0) : x ^ 3 = -4 * x ^ 2 - 28 * x + 2 := by
  unfold cubic at h; linear_combination -h

private theorem weberF_tauStar_sq_ne :
    weberF tauStar ^ 2 ≠ weberF (41 * tauStar) ^ 2 := by
  intro hUV
  have h1 := norm_weberF_tauStar_sq_sub_lt
  have h2 := norm_weberF_forty_one_tauStar_sq_sub_lt
  rw [hUV] at h1
  set W := weberF (41 * tauStar) ^ 2
  set c1 : ℂ := 7070184204499039 / 10 ^ 17
  set c2 : ℂ := (-2035350921022495 + 4913771743471750 * I) / 10 ^ 15
  have hlt : ‖c1 - c2‖ < 1 := by
    calc ‖c1 - c2‖ = ‖(W - c2) - (W - c1)‖ := by ring_nf
      _ ≤ ‖W - c2‖ + ‖W - c1‖ := norm_sub_le _ _
      _ < 1 := (add_lt_add h2 h1).trans (by norm_num)
  have him : |(c1 - c2).im| < 1 := (abs_im_le_norm _).trans_lt hlt
  have hc : (c1 - c2).im = -(4913771743471750 / 10 ^ 15) := by
    simp only [c1, c2, sub_im]
    norm_num
  rw [hc] at him
  norm_num [abs_of_neg] at him

private theorem quad_rel {x y : ℂ} (hx : cubic (-x) = 0) (hy : cubic (-y) = 0) (hxy : x ≠ y) :
    y ^ 2 = -(x + 4) * y - (x ^ 2 + 4 * x + 28) := by
  have h : (y - x) * (y ^ 2 + (x + 4) * y + (x ^ 2 + 4 * x + 28)) = 0 := by
    unfold cubic at hx hy; linear_combination -hy + hx
  rcases mul_eq_zero.1 h with h | h
  · exact absurd (sub_eq_zero.1 h).symm hxy
  · linear_combination h

/-! ### The branch and its jets -/

private theorem branch_main :
    ∃ Jh : ℂ → ℂ, AnalyticAt ℂ Jh J0 ∧ (∀ᶠ z in 𝓝 tauStar, kleinJ (41 * z) = Jh (kleinJ z)) ∧
      deriv Jh J0 = 41 / tauP ^ 2 ∧ deriv (deriv Jh) J0 = jhat2 := by
  have hP : 0 < tauP.im := tauP_im_pos
  have hS : 0 < tauStar.im := tauStar_im_pos
  have h41 : 0 < (41 * tauStar).im := by
    rw [forty_one_mul_tauStar]; simpa using hP
  have hJS : kleinJ tauStar = J0 := kleinJ_tauStar.1.trans kleinJ_tauP
  have hJ41 : kleinJ (41 * tauStar) = J0 := kleinJ_tauStar.2.trans kleinJ_tauP
  have hJ0ne : J0 ≠ 0 := by norm_num [J0]
  have hΔ := Deltac_ne_zero hP
  have hE4 : E4c tauP ^ 3 = J0 * Deltac tauP := by
    rw [← kleinJ_tauP, kleinJ]; field_simp
  have h4P : E4c tauP ≠ 0 := by
    intro h; rw [h] at hE4; simp at hE4; tauto
  have h6P : E6c tauP ≠ 0 := by
    intro h
    have h6 := E6c_sq hP
    rw [h, hE4] at h6
    have h' : (J0 - 1728) * Deltac tauP = 0 := by linear_combination -h6
    rcases mul_eq_zero.1 h' with h' | h'
    · norm_num [J0] at h'
    · exact hΔ h'
  have hτ : tauP ≠ 0 := fun h => by simp [h] at hP
  -- `E₄`, `E₆` at `τ* = γ τ'` and at `41 τ* = τ' + 40`
  have hγ4 := E4c_moebius (-1) 1 (-1) 0 (by norm_num) hP
  have hγ6 := E6c_moebius (-1) 1 (-1) 0 (by norm_num) hP
  rw [← tauStar_eq] at hγ4 hγ6
  push_cast at hγ4 hγ6
  simp only [neg_one_mul, add_zero] at hγ4 hγ6
  have hT4 := E4c_moebius 1 40 0 1 (by norm_num) hP
  have hT6 := E6c_moebius 1 40 0 1 (by norm_num) hP
  push_cast at hT4 hT6
  simp only [one_mul, zero_mul, zero_add, div_one, one_pow] at hT4 hT6
  rw [← forty_one_mul_tauStar] at hT4 hT6
  have h4S : E4c tauStar ≠ 0 := by
    rw [hγ4]; exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 hτ)) h4P
  have h6S : E6c tauStar ≠ 0 := by
    rw [hγ6]; exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 hτ)) h6P
  have h441 : E4c (41 * tauStar) ≠ 0 := by rw [hT4]; exact h4P
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  -- the local inverse of `j` at `τ*`
  have hdS := hasDerivAt_kleinJ hS h4S
  have hd41 := hasDerivAt_kleinJ h41 h441
  have hA : AnalyticAt ℂ kleinJ tauStar :=
    differentiableOn_kleinJ.analyticAt (IsOpen.mem_nhds isOpen_upperSet hS)
  have hA41 : AnalyticAt ℂ kleinJ (41 * tauStar) :=
    differentiableOn_kleinJ.analyticAt (IsOpen.mem_nhds isOpen_upperSet h41)
  have hW : AnalyticAt ℂ weberF tauStar :=
    differentiableOn_weberF.analyticAt (IsOpen.mem_nhds isOpen_upperSet hS)
  have hW41 : AnalyticAt ℂ weberF (41 * tauStar) :=
    differentiableOn_weberF.analyticAt (IsOpen.mem_nhds isOpen_upperSet h41)
  have hd0 : deriv kleinJ tauStar ≠ 0 := by
    rw [hdS.deriv]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by simp [hpi, I_ne_zero]) (hJS ▸ hJ0ne)) h6S)
      h4S
  set g := hA.hasStrictDerivAt.localInverse kleinJ (deriv kleinJ tauStar) tauStar hd0
  have hgA : AnalyticAt ℂ g (kleinJ tauStar) := hA.analyticAt_localInverse hd0
  have hgR : ∀ᶠ J in 𝓝 (kleinJ tauStar), kleinJ (g J) = J :=
    hA.hasStrictDerivAt.eventually_right_inverse hd0
  have hgL : ∀ᶠ z in 𝓝 tauStar, g (kleinJ z) = z :=
    hA.hasStrictDerivAt.eventually_left_inverse hd0
  have hg0 : g (kleinJ tauStar) = tauStar := HasStrictFDerivAt.localInverse_apply_image ..
  have hgD : HasDerivAt g (deriv kleinJ tauStar)⁻¹ (kleinJ tauStar) :=
    (hA.hasStrictDerivAt.to_localInverse hd0).hasDerivAt
  have hgH : ∀ᶠ J in 𝓝 (kleinJ tauStar), 0 < (g J).im := by
    exact hgA.continuousAt.preimage_mem_nhds (by rw [hg0]; exact IsOpen.mem_nhds isOpen_upperSet hS)
  -- the branch `Ĵ(J) = j(41 g(J))` and the curves `a = 𝔣(g)²`, `b = 𝔣(41 g)²`
  set Jh : ℂ → ℂ := fun J => kleinJ (41 * g J) with hJh
  set a : ℂ → ℂ := fun J => weberF (g J) ^ 2 with ha
  set b : ℂ → ℂ := fun J => weberF (41 * g J) ^ 2 with hb
  have h41g : AnalyticAt ℂ (fun J => 41 * g J) (kleinJ tauStar) := analyticAt_const.mul hgA
  have h41g0 : 41 * g (kleinJ tauStar) = 41 * tauStar := by rw [hg0]
  have hJhA : AnalyticAt ℂ Jh (kleinJ tauStar) := hA41.comp_of_eq h41g h41g0
  have haA : AnalyticAt ℂ a (kleinJ tauStar) := (hW.comp_of_eq hgA hg0).pow 2
  have hbA : AnalyticAt ℂ b (kleinJ tauStar) := (hW41.comp_of_eq h41g h41g0).pow 2
  have ha0 : a (kleinJ tauStar) = weberF tauStar ^ 2 := by simp only [ha, hg0]
  have hb0 : b (kleinJ tauStar) = weberF (41 * tauStar) ^ 2 := by simp only [hb, hg0]
  have hJh0 : Jh (kleinJ tauStar) = J0 := by simp only [hJh, hg0, hJ41]
  -- the first derivative, from the modular transformation of `j'`
  have hD1 : deriv Jh (kleinJ tauStar) = 41 / tauP ^ 2 := by
    have hc : HasDerivAt (fun J => 41 * g J) (41 * (deriv kleinJ tauStar)⁻¹) (kleinJ tauStar) :=
      hgD.const_mul 41
    have hd41' := hd41
    rw [← h41g0] at hd41'
    rw [show Jh = kleinJ ∘ fun J => 41 * g J from rfl, (hd41'.comp (kleinJ tauStar) hc).deriv,
      hdS.deriv, hg0, hJ41, hJS, hT4, hT6, hγ4, hγ6]
    field_simp
  refine ⟨Jh, hJS ▸ hJhA, ?_, hJS ▸ hD1, ?_⟩
  · filter_upwards [hgL] with z hz
    simp only [hJh, hz]
  -- the three polynomial identities near `J0`
  have hIa : ∀ᶠ J in 𝓝 (kleinJ tauStar), PolyCert.evalM Gmonos (a J) ((fun J => J) J) = 0 := by
    filter_upwards [hgR, hgH] with J hJ hJim
    exact evalM_Gmonos_weberF hJim hJ
  have hIb : ∀ᶠ J in 𝓝 (kleinJ tauStar), PolyCert.evalM Gmonos (b J) (Jh J) = 0 := by
    filter_upwards [hgH] with J hJim
    exact evalM_Gmonos_weberF (by simpa using hJim) rfl
  have hIP : ∀ᶠ J in 𝓝 (kleinJ tauStar), PolyCert.evalM Pmonos (a J) (b J) = 0 := by
    filter_upwards [hgH] with J hJim
    exact P41_weberF_sq hJim
  obtain ⟨A1, A2⟩ := jet2 Gmonos haA analyticAt_id hIa
  obtain ⟨B1, B2⟩ := jet2 Gmonos hbA hJhA hIb
  obtain ⟨P1, P2⟩ := jet2 Pmonos haA hbA hIP
  rw [ha0] at A1 A2
  simp only [deriv_id', deriv_const', id_eq, hJS, mul_one, mul_zero, add_zero] at A1 A2
  rw [hb0, hJh0, hJS] at B1 B2
  rw [ha0, hb0, hJS] at P1 P2
  rw [hJS] at hD1
  -- exact arithmetic
  set U := weberF tauStar ^ 2
  set V := weberF (41 * tauStar) ^ 2
  have hu : U ^ 3 = -4 * U ^ 2 - 28 * U + 2 := cubic_rel cubic_neg_weberF_tauStar_sq
  have hv : V ^ 2 = -(U + 4) * V - (U ^ 2 + 4 * U + 28) :=
    quad_rel cubic_neg_weberF_tauStar_sq cubic_neg_weberF_forty_one_tauStar_sq
      weberF_tauStar_sq_ne
  have hU0 : U ≠ 0 := by
    intro h; have := cubic_neg_weberF_tauStar_sq; rw [show weberF tauStar ^ 2 = U from rfl, h]
      at this; norm_num [cubic] at this
  have hV0 : V ≠ 0 := by
    intro h; have := cubic_neg_weberF_forty_one_tauStar_sq
    rw [show weberF (41 * tauStar) ^ 2 = V from rfl, h] at this; norm_num [cubic] at this
  set E : Q6 ℚ → ℂ := Q6.ev (Rat.castHom ℂ) U V with hE
  have hX : X.ev ((Rat.castHom ℂ).comp (Int.castRingHom ℚ)) U V = U := by
    simp [X, Q6.ev, P3.ev, P3.C]
  have hY : Y.ev ((Rat.castHom ℂ).comp (Int.castRingHom ℚ)) U V = V := by
    simp [Y, Q6.ev, P3.ev, P3.C]
  have hZ : zJ0.ev ((Rat.castHom ℂ).comp (Int.castRingHom ℚ)) U V = J0 := by
    simp [zJ0, Q6.ev, P3.ev, Q6.C, P3.C, J0]; norm_num
  have hq : ∀ (L : List PolyCert.Mono) (x y : Q6 ℤ),
      E (q (Q6.evalL L x y)) = PolyCert.evalM L (x.ev ((Rat.castHom ℂ).comp
        (Int.castRingHom ℚ)) U V) (y.ev ((Rat.castHom ℂ).comp (Int.castRingHom ℚ)) U V) := by
    intro L x y
    rw [hE, q, Q6.ev_map, Q6.ev_evalL _ hu hv]
  have eM : ∀ x y : Q6 ℚ, E (x.mul y) = E x * E y := fun x y => Q6.ev_mul _ hu hv x y
  have eA : ∀ x y : Q6 ℚ, E (x.add y) = E x + E y := fun x y => Q6.ev_add _ x y
  have eN : ∀ x : Q6 ℚ, E x.neg = -E x := fun x => Q6.ev_neg _ x
  have eS : ∀ x y : Q6 ℚ, E (x.sub y) = E x - E y := fun x y => Q6.ev_sub _ x y
  have eC : ∀ c : ℚ, E (Q6.C c) = c := fun c => by rw [hE, Q6.ev_C]; simp
  obtain ⟨c1, c2, c3, c4, c5⟩ := certificate
  -- name the coefficients
  have kGU : E (gU X) = PolyCert.evalM (PolyCert.dU Gmonos) U J0 := by rw [gU, hq, hX, hZ]
  have kGV : E (gV X) = PolyCert.evalM (PolyCert.dV Gmonos) U J0 := by rw [gV, hq, hX, hZ]
  have kGUU : E (gUU X) = PolyCert.evalM (PolyCert.dU (PolyCert.dU Gmonos)) U J0 := by
    rw [gUU, hq, hX, hZ]
  have kGVU : E (gVU X) = PolyCert.evalM (PolyCert.dV (PolyCert.dU Gmonos)) U J0 := by
    rw [gVU, hq, hX, hZ]
  have kGUV : E (gUV X) = PolyCert.evalM (PolyCert.dU (PolyCert.dV Gmonos)) U J0 := by
    rw [gUV, hq, hX, hZ]
  have kGVV : E (gVV X) = PolyCert.evalM (PolyCert.dV (PolyCert.dV Gmonos)) U J0 := by
    rw [gVV, hq, hX, hZ]
  have kHU : E (gU Y) = PolyCert.evalM (PolyCert.dU Gmonos) V J0 := by rw [gU, hq, hY, hZ]
  have kHV : E (gV Y) = PolyCert.evalM (PolyCert.dV Gmonos) V J0 := by rw [gV, hq, hY, hZ]
  have kHUU : E (gUU Y) = PolyCert.evalM (PolyCert.dU (PolyCert.dU Gmonos)) V J0 := by
    rw [gUU, hq, hY, hZ]
  have kHVU : E (gVU Y) = PolyCert.evalM (PolyCert.dV (PolyCert.dU Gmonos)) V J0 := by
    rw [gVU, hq, hY, hZ]
  have kHUV : E (gUV Y) = PolyCert.evalM (PolyCert.dU (PolyCert.dV Gmonos)) V J0 := by
    rw [gUV, hq, hY, hZ]
  have kHVV : E (gVV Y) = PolyCert.evalM (PolyCert.dV (PolyCert.dV Gmonos)) V J0 := by
    rw [gVV, hq, hY, hZ]
  have kPU : E pU = PolyCert.evalM (PolyCert.dU Pmonos) U V := by rw [pU, hq, hX, hY]
  have kPV : E pV = PolyCert.evalM (PolyCert.dV Pmonos) U V := by rw [pV, hq, hX, hY]
  have kPUU : E pUU = PolyCert.evalM (PolyCert.dU (PolyCert.dU Pmonos)) U V := by
    rw [pUU, hq, hX, hY]
  have kPVU : E pVU = PolyCert.evalM (PolyCert.dV (PolyCert.dU Pmonos)) U V := by
    rw [pVU, hq, hX, hY]
  have kPUV : E pUV = PolyCert.evalM (PolyCert.dU (PolyCert.dV Pmonos)) U V := by
    rw [pUV, hq, hX, hY]
  have kPVV : E pVV = PolyCert.evalM (PolyCert.dV (PolyCert.dV Pmonos)) U V := by
    rw [pVV, hq, hX, hY]
  simp only [← kGU, ← kGV, ← kGUU, ← kGVU, ← kGUV, ← kGVV] at A1 A2
  simp only [← kHU, ← kHV, ← kHUU, ← kHVU, ← kHUV, ← kHVV] at B1 B2
  simp only [← kPU, ← kPV, ← kPUU, ← kPVU, ← kPUV, ← kPVV] at P1 P2
  -- solve for the jets
  have hGV : E (gV X) ≠ 0 := by
    rw [kGV]; simp [Gmonos, PolyCert.dV, PolyCert.evalM, hU0]
  have hGU : E (gU X) ≠ 0 := by
    intro h; rw [h] at A1; apply hGV; linear_combination A1
  have ha1 : deriv a J0 = E a1 := by
    apply mul_left_cancel₀ hGU
    have := congrArg E c1; rw [eM, eN] at this
    linear_combination A1 - this
  have ha2 : deriv (deriv a) J0 = E a2 := by
    apply mul_left_cancel₀ hGU
    have := congrArg E c2; simp only [eM, eN, eA] at this
    rw [ha1] at A2
    linear_combination A2 - this
  have hpv : E pV * E pV.inv = 1 := by rw [← eM, c3, eC]; simp
  have hb1 : deriv b J0 = E b1 := by
    rw [b1, eM, eN, eM, ← ha1]
    linear_combination (E pV.inv) * P1 - deriv b J0 * hpv
  have hb2 : deriv (deriv b) J0 = E b2 := by
    rw [b2, eM, eN]; simp only [eM, eA]
    rw [← ha1, ← ha2, ← hb1]
    linear_combination (E pV.inv) * P2 - deriv (deriv b) J0 * hpv
  have hhv : E (gV Y) * E (gV Y).inv = 1 := by rw [← eM, c4, eC]; simp
  have hj1 : deriv Jh J0 = E j1 := by
    rw [j1, eM, eN, eM, ← hb1]
    linear_combination (E (gV Y).inv) * B1 - deriv Jh J0 * hhv
  have hj2 : deriv (deriv Jh) J0 = E j2 := by
    rw [j2, eM, eN]; simp only [eM, eA]
    rw [← hb1, ← hb2, ← hj1]
    linear_combination (E (gV Y).inv) * B2 - deriv (deriv Jh) J0 * hhv
  -- the final identity
  have hfin := congrArg E c5
  simp only [eM, eS, eC] at hfin
  have hqJ : E (q zJ0) = J0 := by rw [hE, q, Q6.ev_map, hZ]
  have hj1' : E j1 = 41 / tauP ^ 2 := hj1 ▸ hD1
  rw [hqJ, hj1'] at hfin
  have hK : ((Kq : ℚ) : ℂ) = 2 / 3 - (s2 : ℂ) / 6 + J0 / (2 * (J0 - 1728)) := by
    simp only [Kq, s2, J0]; push_cast; ring
  rw [hK] at hfin
  rw [hj2, jhat2]
  have hsq := tauP_sq
  have hJ1728 : J0 - 1728 ≠ 0 := by norm_num [J0]
  field_simp
  field_simp at hfin
  linear_combination hfin + (1700352 - 1722 * J0 + 246 * J0 * (s2 : ℂ) - 425088 * (s2 : ℂ)) * hsq

end BranchJets

/-- **The 2-jet of the degree-41 correspondence at the fixed point.** There is $\hat J$ analytic
at $J_0$ with $j(41 z) = \hat J(j(z))$ near $\tau^*$, $\hat J'(J_0) = 41/\tau'^2$, and
$\hat J''(J_0)$ equals `jhat2`. -/
theorem exists_kleinJ_branch :
    ∃ Jh : ℂ → ℂ, AnalyticAt ℂ Jh J0 ∧ (∀ᶠ z in 𝓝 tauStar, kleinJ (41 * z) = Jh (kleinJ z)) ∧
      deriv Jh J0 = 41 / tauP ^ 2 ∧ deriv (deriv Jh) J0 = jhat2 :=
  BranchJets.branch_main

end

end MathlibExt.Analysis.Ramanujan.Chudnovsky
