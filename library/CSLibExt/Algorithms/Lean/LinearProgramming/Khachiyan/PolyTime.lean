/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.LinearProgramming.Khachiyan.SizeBounds
public import CSLibExt.Computability.Complexity.PolyTimeKit.Basic
public import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
public import CSLibExt.Computability.Complexity.PolyTimeKit.Int
public import CSLibExt.Computability.Complexity.PolyTimeKit.List
public import CSLibExt.Computability.Complexity.PolyTimeKit.ListBasic
public import CSLibExt.Computability.Complexity.PolyTimeKit.Loop
public import CSLibExt.Computability.Complexity.PolyTimeKit.NatArith
public import CSLibExt.Computability.Complexity.PolyTimeKit.NatBasic

/-!
# Khachiyan's ellipsoid method runs in polynomial time

The decision procedure `lpAlgo` for the feasibility of a system $A x \le b$ of linear
inequalities with integer data is computable in polynomial time (`isPolyTime_lpAlgo`): some Turing
machine computes it with a running time bounded by a polynomial in the length of the canonical
binary encoding of the instance.

The proof follows the structure of the procedure. Each of its parts (powers of two, truncated dot
products, the parameters of the method, the test for a violated inequality, the rounded central
cut, the box test, one step of the method) gets a closure lemma in composed form: if its arguments
are computed from an input $a$ in polynomial time, then so is its value, provided that the
dimensions and the exponents it receives are bounded by a polynomial in the encoding length of
$a$. The method has a single loop. Write $d$ for the dimension, $m$ for the number of
inequalities, $\beta$ for the bit length of the data and $L = d + m + \beta$. The loop runs at
most $232 (L + 1)^4$ times, and every state it visits consists of $d + d^2$ integers of absolute
value at most $2^{\tau + p}$ with $\tau + p + 1 \le 3000 (L + 1)^4$
(`ellipsoidDecide_state_bound`), so every state has encoding length polynomial in $L$
(`isPolyTime_ellipsoidDecide`). Finally $d$, $m$ and $\beta$ are bounded by the encoding length of
the instance. Grötschel, Lovász and Schrijver argue in the same way for their central-cut
ellipsoid method: their Lemma (3.2.8) bounds the centres and matrices, which keeps every
intermediate number of polynomial encoding length and hence every arithmetic step polynomial.

## References

* [M. Grötschel, L. Lovász, A. Schrijver, *Geometric Algorithms and Combinatorial Optimization*
  (§3.2, Lemma (3.2.8) and the remark after it, p. 88)][grotschel1988geometric]
* [M. Grötschel, L. Lovász, A. Schrijver, *Geometric Algorithms and Combinatorial Optimization*
  (Chapter 3 introduction, p. 64)][grotschel1988geometric], which credits L. G. Khachiyan (1979)
  with adapting the ellipsoid method to check the feasibility of a system of linear inequalities
  in polynomial time.
-/

public section

namespace Cslib.Algorithms.Lean.LinearProgramming.Khachiyan

open MetaMathlibExt ComplexityTheory BitstringEncoding Cslib.Complexity Cslib.Complexity.PolyTimeKit

-- Closes `t.….length ≤ Polynomial.X.eval (bitEncode t).length` for a list component `t.…` of a
-- tuple `t`.
local macro "len_le " e:term : tactic =>
  `(tactic| (have := length_le_length_bitEncode $e
             simp only [Polynomial.eval_X, length_bitEncode_prod]
             omega))

/-! ### Encoding lengths -/

section Lengths

variable {β : Type} [BitstringEncoding β]

private theorem length_bitEncode_getD_le (l : List β) (r : ℕ) (d : β) :
    (bitEncode (l.getD r d)).length ≤ (bitEncode l).length + (bitEncode d).length := by
  rcases lt_or_ge r l.length with h | h
  · rw [List.getD_eq_getElem _ _ h]
    have := length_bitEncode_le_of_mem (List.getElem_mem h)
    omega
  · rw [List.getD_eq_default _ _ h]
    omega

private theorem length_bitEncode_int_le {x : ℤ} {k : ℕ} (h : |x| ≤ pow2 k) :
    (bitEncode x).length ≤ k + 4 := by
  have := size_natAbs_le_of_abs_le_pow2 h
  rw [length_bitEncode_int]
  omega

private theorem size_fst_le_of_mem {l : List (ℕ × Bool)} {x : ℕ × Bool} (hx : x ∈ l) :
    x.1.size ≤ (bitEncode l).length := by
  have h1 := length_bitEncode_le_of_mem hx
  have h2 := length_bitEncode_prod x
  rw [MetaMathlibExt.BinaryNatEncoding.length_bitEncode] at h2
  omega

private theorem foldl_inv {σ γ : Type} (P : σ → Prop) (f : σ → γ → σ) (l : List γ) (s : σ)
    (h0 : P s) (hf : ∀ s b, b ∈ l → P s → P (f s b)) : P (l.foldl f s) := by
  induction l generalizing s with
  | nil => exact h0
  | cons b l ih =>
    exact ih (f s b) (hf s b (by simp) h0) fun s b' hb' hs => hf s b' (by simp [hb']) hs

-- The encoding length of a state in the box `[-2^k, 2^k]` with `d` coordinates.
private theorem length_bitEncode_state_le {d k : ℕ} {s : Bool × List ℤ × List (List ℤ)}
    (h : StateInBox d (pow2 k) s) :
    (bitEncode s).length ≤
      4 + 2 * (d * (2 * (k + 4) + 1)) + d * (2 * (d * (2 * (k + 4) + 1)) + 1) := by
  obtain ⟨hu, hQ, hrow, hux, hQx⟩ := h
  have h1 : (bitEncode s.2.1).length ≤ d * (2 * (k + 4) + 1) := by
    have := length_bitEncode_list_le (l := s.2.1) (m := k + 4) fun x hx =>
      length_bitEncode_int_le (hux x hx)
    rwa [hu] at this
  have h2 : (bitEncode s.2.2).length ≤ d * (2 * (d * (2 * (k + 4) + 1)) + 1) := by
    have := length_bitEncode_list_le (l := s.2.2) (m := d * (2 * (k + 4) + 1)) fun row hr => by
      have := length_bitEncode_list_le (l := row) (m := k + 4) fun x hx =>
        length_bitEncode_int_le (hQx row hr x hx)
      rwa [hrow row hr] at this
    rwa [hQ] at this
  rw [length_bitEncode_prod, length_bitEncode_prod, length_bitEncode_bool]
  generalize d * (2 * (k + 4) + 1) = R at h1 h2 ⊢
  generalize d * (2 * R + 1) = S at h2 ⊢
  omega

end Lengths

/-! ### Arithmetic helpers -/

section Helpers

variable {α : Type} [BitstringEncoding α] [Decodable α]

private theorem polyUnary {n : α → ℕ} (hn : IsPolyTime n) (p : Polynomial ℕ)
    (hb : ∀ a, n a ≤ p.eval (bitEncode a).length) :
    IsPolyTime fun a => List.replicate (n a) false :=
  polyListReplicate hn (isPolyTime_const false) p hb

private theorem polySqInt {f : α → ℤ} (hf : IsPolyTime f) : IsPolyTime fun a => f a ^ 2 := by
  simpa only [sq] using polyMulInt hf hf

/-- **Powers of two with polynomially bounded exponents are polynomial-time.** Let $\alpha$ be a
polynomial-time decodable type (one can test in polynomial time whether a bit string encodes an
element of $\alpha$, and bring it to the canonical encoding of that element). Let
$k : \alpha \to \mathbb{N}$ be computable in polynomial time, that is, by a Turing machine whose
running time on the canonical binary encoding of the input is bounded by a polynomial in the length
$|a|$ of that encoding, and let $k(a) \le q(|a|)$ for every $a$, for a polynomial $q$ with natural
coefficients. Then the map $a \mapsto 2^{k(a)}$, with integer values, is computable in polynomial
time. -/
theorem isPolyTime_pow2 {k : α → ℕ} (hk : IsPolyTime k) (p : Polynomial ℕ)
    (hb : ∀ a, k a ≤ p.eval (bitEncode a).length) : IsPolyTime fun a => pow2 (k a) :=
  polyCastInt (polyPow2Nat hk p hb)

-- Decoding a magnitude–sign pair `(k, s)` as `k` or `-k` is polynomial-time.
private theorem isPolyTime_decodeInt {f : α → ℕ × Bool} (hf : IsPolyTime f) :
    IsPolyTime fun a => decodeInt (f a) :=
  polyIf (polySnd hf) (polyCastInt (polyFst hf)) (polyNegInt (polyCastInt (polyFst hf)))

/-- **Truncated dot products are polynomial-time.** Let $\alpha$ be a polynomial-time decodable type
(one can test in polynomial time whether a bit string encodes an element of $\alpha$, and bring it
to the canonical encoding of that element). Let $d : \alpha \to \mathbb{N}$ and two maps $u, v$ from
$\alpha$ to finite sequences of integers be computable in polynomial time, that is, by a Turing
machine whose running time on the canonical binary encoding of the input is bounded by a polynomial
in the length $|a|$ of that encoding. If $d(a) \le q(|a|)$ for every $a$, for a polynomial $q$ with
natural coefficients, then the map $a \mapsto \sum_{j < d(a)} u(a)_j \, v(a)_j$, in which an entry
beyond the end of a sequence counts as $0$, is computable in polynomial time. -/
theorem isPolyTime_dotD {d : α → ℕ} {u v : α → List ℤ} (hd : IsPolyTime d) (hu : IsPolyTime u)
    (hv : IsPolyTime v) (pd : Polynomial ℕ) (hdb : ∀ a, d a ≤ pd.eval (bitEncode a).length) :
    IsPolyTime fun a => dotD (d a) (u a) (v a) :=
  polyListSumInt (polyListRangeMap
    (g := fun t : (List ℤ × List ℤ) × ℕ => t.1.1.getD t.2 0 * t.1.2.getD t.2 0) hd (polyProd hu hv)
    (polyMulInt
        (polyListGetD (polyFst (polyFst isPolyTime_id)) (polySnd isPolyTime_id)
            (isPolyTime_const 0))
      (polyListGetD (polySnd (polyFst isPolyTime_id)) (polySnd isPolyTime_id) (isPolyTime_const 0)))
          pd hdb)

/-! ### Parameters -/

-- The exponent `σ` of the initial radius is polynomial-time in `(d, m, β)`.
private theorem isPolyTime_boundExp {d m β : α → ℕ} (hd : IsPolyTime d) (hm : IsPolyTime m)
    (hβ : IsPolyTime β) : IsPolyTime fun a => boundExp (d a) (m a) (β a) :=
  have h2dm := polyAddNat (polyMulNat (isPolyTime_const 2) hd) hm
  polyAddNat (polyAddNat (polyMulNat h2dm (polyAddNat (polyAddNat (polyAddNat h2dm hm)
    (polyMulNat (isPolyTime_const 2) hβ)) (isPolyTime_const 1))) hd) (isPolyTime_const 1)

-- The exponent `e` of the relaxation is polynomial-time in `(d, m, β)`.
private theorem isPolyTime_slackExp {d m β : α → ℕ} (hd : IsPolyTime d) (hm : IsPolyTime m)
    (hβ : IsPolyTime β) : IsPolyTime fun a => slackExp (d a) (m a) (β a) :=
  polyAddNat (polyAddNat (polyMulNat hm (polyAddNat (polyAddNat (polyAddNat hm hd)
    (polyMulNat (isPolyTime_const 2) hβ)) (isPolyTime_const 2))) hm) (isPolyTime_const 1)

-- The exponent `ρ` of the inner radius is polynomial-time in `(d, m, β)`.
private theorem isPolyTime_radiusExp {d m β : α → ℕ} (hd : IsPolyTime d) (hm : IsPolyTime m)
    (hβ : IsPolyTime β) : IsPolyTime fun a => radiusExp (d a) (m a) (β a) :=
  polyAddNat (polyAddNat (isPolyTime_slackExp hd hm hβ) hd) hβ

-- The number `N` of steps is polynomial-time in `(d, m, β)`.
private theorem isPolyTime_iterCount {d m β : α → ℕ} (hd : IsPolyTime d) (hm : IsPolyTime m)
    (hβ : IsPolyTime β) : IsPolyTime fun a => iterCount (d a) (m a) (β a) :=
  polyMulNat (polyMulNat (polyMulNat (isPolyTime_const 8) hd) hd)
    (polyAddNat (polyAddNat (isPolyTime_boundExp hd hm hβ) (isPolyTime_radiusExp hd hm hβ))
      (isPolyTime_const 1))

-- The exponent `τ` of the box is polynomial-time in `(d, m, β)`.
private theorem isPolyTime_boxExp {d m β : α → ℕ} (hd : IsPolyTime d) (hm : IsPolyTime m)
    (hβ : IsPolyTime β) : IsPolyTime fun a => boxExp (d a) (m a) (β a) :=
  polyAddNat
      (polyAddNat (polyAddNat (polyMulNat (isPolyTime_const 2) (isPolyTime_iterCount hd hm hβ))
    (polyMulNat (isPolyTime_const 2) (isPolyTime_boundExp hd hm hβ))) hd) (isPolyTime_const 2)

-- The precision `p` is polynomial-time in `(d, m, β)`.
private theorem isPolyTime_precision {d m β : α → ℕ} (hd : IsPolyTime d) (hm : IsPolyTime m)
    (hβ : IsPolyTime β) : IsPolyTime fun a => precision (d a) (m a) (β a) :=
  polyAddNat (polyAddNat (polyAddNat (polyMulNat (isPolyTime_const 4)
    (polyAddNat (isPolyTime_boxExp hd hm hβ) (isPolyTime_radiusExp hd hm hβ)))
    (isPolyTime_iterCount hd hm hβ)) (polyMulNat (isPolyTime_const 2) hd)) (isPolyTime_const 20)

/-! ### One step -/

-- The test whether the centre `u · 2^(-p)` violates the relaxed inequality
-- `row · x ≤ b_r + 2^(-e)` is polynomial-time, for polynomially bounded `d` and `p`.
private theorem isPolyTime_violated {d p e : α → ℕ} {u row : α → List ℤ} {br : α → ℤ}
    (hd : IsPolyTime d) (hp : IsPolyTime p) (he : IsPolyTime e) (hu : IsPolyTime u)
    (hrow : IsPolyTime row) (hbr : IsPolyTime br) (pd : Polynomial ℕ)
    (hdb : ∀ a, d a ≤ pd.eval (bitEncode a).length) (pp : Polynomial ℕ)
    (hpb : ∀ a, p a ≤ pp.eval (bitEncode a).length) :
    IsPolyTime fun a => violated (d a) (p a) (e a) (u a) (row a) (br a) :=
  polyLtInt (polyAddInt (polyMulInt hbr (isPolyTime_pow2 hp pp hpb))
      (isPolyTime_pow2 (polySubNat hp he) pp fun a => (Nat.sub_le _ _).trans (hpb a)))
    (isPolyTime_dotD hd hrow hu pd hdb)

-- The test `-B ≤ x ≤ B` is polynomial-time.
private theorem isPolyTime_inBox {B x : α → ℤ} (hB : IsPolyTime B) (hx : IsPolyTime x) :
    IsPolyTime fun a => inBox (B a) (x a) :=
  polyAnd (polyLeInt hx hB) (polyLeInt (polyNegInt hB) hx)

-- The rounded root `max(1, ⌊√(2^p · max(0, c · w))⌋)` of the cut norm is polynomial-time, for
-- polynomially bounded `d` and `p`.
private theorem isPolyTime_cutRoot {d p : α → ℕ} {c w : α → List ℤ} (hd : IsPolyTime d)
    (hp : IsPolyTime p) (hc : IsPolyTime c) (hw : IsPolyTime w) (pd : Polynomial ℕ)
    (hdb : ∀ a, d a ≤ pd.eval (bitEncode a).length) (pp : Polynomial ℕ)
    (hpb : ∀ a, p a ≤ pp.eval (bitEncode a).length) :
    IsPolyTime fun a => cutRoot (d a) (p a) (c a) (w a) :=
  polyCastInt (polyMaxNat (isPolyTime_const 1) (polySqrtNat
    (polyMulNat (polyToNatInt (isPolyTime_dotD hd hc hw pd hdb)) (polyPow2Nat hp pp hpb))))

-- The rounded cut direction `(⌊w_i 2^p / h⌋)_{i < d}` is polynomial-time, for polynomially
-- bounded `d` and `p`.
private theorem isPolyTime_cutDir {d p : α → ℕ} {w : α → List ℤ} {h : α → ℤ} (hd : IsPolyTime d)
    (hp : IsPolyTime p) (hw : IsPolyTime w) (hh : IsPolyTime h) (pd : Polynomial ℕ)
    (hdb : ∀ a, d a ≤ pd.eval (bitEncode a).length) (pp : Polynomial ℕ)
    (hpb : ∀ a, p a ≤ pp.eval (bitEncode a).length) :
    IsPolyTime fun a => cutDir (d a) (p a) (w a) (h a) :=
  polyListRangeMap (c := fun a => (w a, pow2 (p a), h a))
    (g := fun t : (List ℤ × ℤ × ℤ) × ℕ => t.1.1.getD t.2 0 * t.1.2.1 / t.1.2.2) hd
    (polyProd hw (polyProd (isPolyTime_pow2 hp pp hpb) hh))
    (polyEdivInt
      (polyMulInt
          (polyListGetD (polyFst (polyFst isPolyTime_id)) (polySnd isPolyTime_id)
              (isPolyTime_const 0))
        (polyFst (polySnd (polyFst isPolyTime_id)))) (polySnd (polySnd (polyFst isPolyTime_id)))) pd
            hdb

-- The rounded centre update `(u_i - ⌊g_i / (d + 1)⌋)_{i < d}` is polynomial-time, for
-- polynomially bounded `d`.
private theorem isPolyTime_nextCenterD {d : α → ℕ} {u bv : α → List ℤ} (hd : IsPolyTime d)
    (hu : IsPolyTime u) (hbv : IsPolyTime bv) (pd : Polynomial ℕ)
    (hdb : ∀ a, d a ≤ pd.eval (bitEncode a).length) :
    IsPolyTime fun a => nextCenterD (d a) (u a) (bv a) :=
  polyListRangeMap (c := fun a => (u a, bv a, (d a : ℤ) + 1))
    (g := fun t : (List ℤ × List ℤ × ℤ) × ℕ => t.1.1.getD t.2 0 - t.1.2.1.getD t.2 0 / t.1.2.2) hd
    (polyProd hu (polyProd hbv (polyAddInt (polyCastInt hd) (isPolyTime_const 1))))
    (polySubInt
        (polyListGetD (polyFst (polyFst isPolyTime_id)) (polySnd isPolyTime_id)
            (isPolyTime_const 0))
      (polyEdivInt
        (polyListGetD (polyFst (polySnd (polyFst isPolyTime_id))) (polySnd isPolyTime_id)
            (isPolyTime_const 0))
        (polySnd (polySnd (polyFst isPolyTime_id))))) pd hdb

-- One entry of the matrix update.
private theorem polyEntry {d p : α → ℕ} {q bi bj : α → ℤ} (hd : IsPolyTime d)
    (hp : IsPolyTime p) (hq : IsPolyTime q) (hbi : IsPolyTime bi) (hbj : IsPolyTime bj)
    (pp : Polynomial ℕ) (hpb : ∀ a, p a ≤ pp.eval (bitEncode a).length) :
    IsPolyTime fun a => (d a : ℤ) ^ 2 * (((d a : ℤ) + 1) * pow2 (p a) * q a - 2 * bi a * bj a) /
      (((d a : ℤ) ^ 2 - 1) * ((d a : ℤ) + 1) * pow2 (p a)) :=
  polyEdivInt (polyMulInt (polySqInt (polyCastInt hd)) (polySubInt
      (polyMulInt (polyMulInt (polyAddInt (polyCastInt hd) (isPolyTime_const 1))
        (isPolyTime_pow2 hp pp hpb)) hq) (polyMulInt (polyMulInt (isPolyTime_const 2) hbi) hbj)))
    (polyMulInt (polyMulInt (polySubInt (polySqInt (polyCastInt hd)) (isPolyTime_const 1))
      (polyAddInt (polyCastInt hd) (isPolyTime_const 1))) (isPolyTime_pow2 hp pp hpb))

/-- **The initial state of the ellipsoid method is polynomial-time.** Let $\alpha$ be a
polynomial-time decodable type (one can test in polynomial time whether a bit string encodes an
element of $\alpha$, and bring it to the canonical encoding of that element). Let
$d, k : \alpha \to \mathbb{N}$ be computable in polynomial time, that is, by a Turing machine whose
running time on the canonical binary encoding of the input is bounded by a polynomial in the length
$|a|$ of that encoding, and let $d(a) \le q_d(|a|)$ and $k(a) \le q_k(|a|)$ for every $a$, for
polynomials $q_d$ and $q_k$ with natural coefficients. Then the map sending $a$ to the initial state
of the ellipsoid method in dimension $d(a)$ with scale $2^{k(a)}$ is computable in polynomial time.
That state has its acceptance flag unset, the zero vector of length $d(a)$ as centre, and as matrix
the $d(a) \times d(a)$ diagonal matrix whose diagonal entries are $2^{k(a)}$. -/
theorem isPolyTime_initState {d k : α → ℕ} (hd : IsPolyTime d) (hk : IsPolyTime k)
    (pd : Polynomial ℕ) (hdb : ∀ a, d a ≤ pd.eval (bitEncode a).length) (pk : Polynomial ℕ)
    (hkb : ∀ a, k a ≤ pk.eval (bitEncode a).length) :
    IsPolyTime fun a => initState (d a) (k a) :=
  polyProd (isPolyTime_const false) (polyProd (polyListReplicate hd (isPolyTime_const 0) pd hdb)
    (polyListRangeMap (c := fun a => (List.range (d a), pow2 (k a)))
      (g := fun t : (List ℕ × ℤ) × ℕ => t.1.1.map fun j => if decide (t.2 = j) then t.1.2 else 0)
      hd (polyProd (polyListRange hd pd hdb) (isPolyTime_pow2 hk pk hkb))
      (polyListMap (c := fun t : (List ℕ × ℤ) × ℕ => (t.2, t.1.2)) (l := fun t => t.1.1)
        (g := fun s : (ℕ × ℤ) × ℕ => if decide (s.1.1 = s.2) then s.1.2 else 0)
        (polyProd (polySnd isPolyTime_id) (polySnd (polyFst isPolyTime_id)))
            (polyFst (polyFst isPolyTime_id))
        (polyIf (polyEqNat (polyFst (polyFst isPolyTime_id)) (polySnd isPolyTime_id))
          (polySnd (polyFst isPolyTime_id)) (isPolyTime_const 0)))
      pd hdb))

end Helpers

/-! ### Loops over the coordinates, with the dimension in unary -/

-- `findCut` with the dimension and the precision given as the lengths of lists.
private theorem polyU_findCut :
    IsPolyTime fun x : List Bool × List Bool × ℕ × List (List ℤ) × List ℤ × List ℤ =>
      findCut x.1.length x.2.1.length x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 := by
  have hf : IsPolyTime fun t : (List Bool × List Bool × ℕ × List (List ℤ) × List ℤ × List ℤ) ×
      (Bool × List ℤ) × ℕ =>
      if t.2.1.1 then t.2.1 else
        if violated t.1.1.length t.1.2.1.length t.1.2.2.1 t.1.2.2.2.2.2
            (t.1.2.2.2.1.getD t.2.2 []) (t.1.2.2.2.2.1.getD t.2.2 0)
        then (true, t.1.2.2.2.1.getD t.2.2 []) else t.2.1 :=
    polyIf (polyFst (polyFst (polySnd isPolyTime_id))) (polyFst (polySnd isPolyTime_id))
      (polyIf (isPolyTime_violated (polyListLength (polyFst (polyFst isPolyTime_id)))
          (polyListLength (polyFst (polySnd (polyFst isPolyTime_id))))
          (polyFst (polySnd (polySnd (polyFst isPolyTime_id))))
          (polySnd (polySnd (polySnd (polySnd (polySnd (polyFst isPolyTime_id))))))
          (polyListGetD (polyFst (polySnd (polySnd (polySnd (polyFst isPolyTime_id)))))
            (polySnd (polySnd isPolyTime_id)) (isPolyTime_const []))
          (polyListGetD (polyFst (polySnd (polySnd (polySnd (polySnd (polyFst isPolyTime_id))))))
            (polySnd (polySnd isPolyTime_id)) (isPolyTime_const 0))
          Polynomial.X (fun t => by len_le t.1.1) Polynomial.X (fun t => by len_le t.1.2.1))
        (polyProd (isPolyTime_const true)
          (polyListGetD (polyFst (polySnd (polySnd (polySnd (polyFst isPolyTime_id)))))
            (polySnd (polySnd isPolyTime_id)) (isPolyTime_const [])))
        (polyFst (polySnd isPolyTime_id)))
  refine polyFoldl (c := fun x : List Bool × List Bool × ℕ × List (List ℤ) × List ℤ × List ℤ => x)
    (l := fun x : List Bool × List Bool × ℕ × List (List ℤ) × List ℤ × List ℤ =>
      List.range x.2.2.2.1.length)
    (init := fun _ => (false, [])) isPolyTime_id
    (polyListRange (polyListLength (polyFst (polySnd (polySnd (polySnd isPolyTime_id)))))
      Polynomial.X fun x => by len_le x.2.2.2.1)
    (isPolyTime_const _) hf (Polynomial.X + Polynomial.C 3) fun x j _ => ?_
  have hA : (bitEncode x.2.2.2.1).length ≤ (bitEncode x).length := by
    simp only [length_bitEncode_prod]; omega
  refine le_trans (foldl_inv (fun s : Bool × List ℤ =>
    (bitEncode s).length ≤ (bitEncode x.2.2.2.1).length + 3) _ _ _ ?_ ?_) ?_
  · simp only [length_bitEncode_prod, length_bitEncode_bool, bitEncode_nil, List.length_nil]
    omega
  · intro s r _ hs
    dsimp only
    split_ifs
    · exact hs
    · have := length_bitEncode_getD_le x.2.2.2.1 r []
      simp only [length_bitEncode_prod, length_bitEncode_bool, bitEncode_nil,
        List.length_nil] at this ⊢
      omega
    · exact hs
  · simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    omega

-- `mulVecD` with the dimension given as the length of a list.
private theorem polyU_mulVecD :
    IsPolyTime fun x : List Bool × List (List ℤ) × List ℤ => mulVecD x.1.length x.2.1 x.2.2 :=
  polyListRangeMap (c := fun x : List Bool × List (List ℤ) × List ℤ => x)
    (g := fun t : (List Bool × List (List ℤ) × List ℤ) × ℕ =>
      dotD t.1.1.length (t.1.2.1.getD t.2 []) t.1.2.2)
    (polyListLength (polyFst isPolyTime_id)) isPolyTime_id
    (isPolyTime_dotD (polyListLength (polyFst (polyFst isPolyTime_id)))
      (polyListGetD (polyFst (polySnd (polyFst isPolyTime_id))) (polySnd isPolyTime_id)
          (isPolyTime_const []))
      (polySnd (polySnd (polyFst isPolyTime_id))) Polynomial.X fun t => by len_le t.1.1)
    Polynomial.X fun x => by len_le x.1

-- `nextMatrixD` with the dimension and the precision given as the lengths of lists.
private theorem polyU_nextMatrixD :
    IsPolyTime fun x : List Bool × List Bool × List (List ℤ) × List ℤ =>
      nextMatrixD x.1.length x.2.1.length x.2.2.1 x.2.2.2 :=
  polyListRangeMap (c := fun x : List Bool × List Bool × List (List ℤ) × List ℤ => x)
    (g := fun t : (List Bool × List Bool × List (List ℤ) × List ℤ) × ℕ =>
      (List.range t.1.1.length).map fun j => (t.1.1.length : ℤ) ^ 2 *
        (((t.1.1.length : ℤ) + 1) * pow2 t.1.2.1.length * (t.1.2.2.1.getD t.2 []).getD j 0 -
          2 * t.1.2.2.2.getD t.2 0 * t.1.2.2.2.getD j 0) /
        (((t.1.1.length : ℤ) ^ 2 - 1) * ((t.1.1.length : ℤ) + 1) * pow2 t.1.2.1.length))
    (polyListLength (polyFst isPolyTime_id)) isPolyTime_id
    (polyListRangeMap (c := fun t : (List Bool × List Bool × List (List ℤ) × List ℤ) × ℕ => t)
      (g := fun s : ((List Bool × List Bool × List (List ℤ) × List ℤ) × ℕ) × ℕ =>
        (s.1.1.1.length : ℤ) ^ 2 *
          (((s.1.1.1.length : ℤ) + 1) * pow2 s.1.1.2.1.length *
              (s.1.1.2.2.1.getD s.1.2 []).getD s.2 0 -
            2 * s.1.1.2.2.2.getD s.1.2 0 * s.1.1.2.2.2.getD s.2 0) /
          (((s.1.1.1.length : ℤ) ^ 2 - 1) * ((s.1.1.1.length : ℤ) + 1) *
            pow2 s.1.1.2.1.length))
      (polyListLength (polyFst (polyFst isPolyTime_id))) isPolyTime_id
      (polyEntry (polyListLength (polyFst (polyFst (polyFst isPolyTime_id))))
        (polyListLength (polyFst (polySnd (polyFst (polyFst isPolyTime_id)))))
        (polyListGetD (polyListGetD (polyFst (polySnd (polySnd (polyFst (polyFst isPolyTime_id)))))
          (polySnd (polyFst isPolyTime_id)) (isPolyTime_const [])) (polySnd isPolyTime_id)
              (isPolyTime_const 0))
        (polyListGetD (polySnd (polySnd (polySnd (polyFst (polyFst isPolyTime_id)))))
          (polySnd (polyFst isPolyTime_id)) (isPolyTime_const 0))
        (polyListGetD (polySnd (polySnd (polySnd (polyFst (polyFst isPolyTime_id)))))
          (polySnd isPolyTime_id) (isPolyTime_const 0))
        Polynomial.X fun s => by len_le s.1.1.2.1)
      Polynomial.X fun t => by len_le t.1.1)
    Polynomial.X fun x => by len_le x.1

-- `stateOK` with the dimension given as the length of a list.
private theorem polyU_stateOK :
    IsPolyTime fun x : List Bool × ℤ × List ℤ × List (List ℤ) =>
      stateOK x.1.length x.2.1 x.2.2.1 x.2.2.2 :=
  polyAnd
    (polyListAll (c := fun x : List Bool × ℤ × List ℤ × List (List ℤ) => x)
      (l := fun x : List Bool × ℤ × List ℤ × List (List ℤ) => List.range x.1.length)
      (g := fun t : (List Bool × ℤ × List ℤ × List (List ℤ)) × ℕ =>
        inBox t.1.2.1 (t.1.2.2.1.getD t.2 0))
      isPolyTime_id
          (polyListRange (polyListLength (polyFst isPolyTime_id)) Polynomial.X fun x => by len_le
              x.1)
      (isPolyTime_inBox (polyFst (polySnd (polyFst isPolyTime_id)))
        (polyListGetD (polyFst (polySnd (polySnd (polyFst isPolyTime_id)))) (polySnd isPolyTime_id)
          (isPolyTime_const 0))))
    (polyListAll (c := fun x : List Bool × ℤ × List ℤ × List (List ℤ) => x)
      (l := fun x : List Bool × ℤ × List ℤ × List (List ℤ) => List.range x.1.length)
      (g := fun t : (List Bool × ℤ × List ℤ × List (List ℤ)) × ℕ =>
        (List.range t.1.1.length).all fun j => inBox t.1.2.1 ((t.1.2.2.2.getD t.2 []).getD j 0))
      isPolyTime_id
          (polyListRange (polyListLength (polyFst isPolyTime_id)) Polynomial.X fun x => by len_le
              x.1)
      (polyListAll (c := fun t : (List Bool × ℤ × List ℤ × List (List ℤ)) × ℕ => t)
        (l := fun t : (List Bool × ℤ × List ℤ × List (List ℤ)) × ℕ => List.range t.1.1.length)
        (g := fun s : ((List Bool × ℤ × List ℤ × List (List ℤ)) × ℕ) × ℕ =>
          inBox s.1.1.2.1 ((s.1.1.2.2.2.getD s.1.2 []).getD s.2 0))
        isPolyTime_id (polyListRange (polyListLength (polyFst (polyFst isPolyTime_id))) Polynomial.X
          fun t => by len_le t.1.1)
        (isPolyTime_inBox (polyFst (polySnd (polyFst (polyFst isPolyTime_id))))
          (polyListGetD
              (polyListGetD (polySnd (polySnd (polySnd (polyFst (polyFst isPolyTime_id)))))
            (polySnd (polyFst isPolyTime_id)) (isPolyTime_const [])) (polySnd isPolyTime_id)
                (isPolyTime_const 0)))))

/-! ### The step -/

section Step

variable {α : Type} [BitstringEncoding α] [Decodable α]

-- The search for the first relaxed inequality violated at the centre is polynomial-time, for
-- polynomially bounded `d` and `p`.
private theorem isPolyTime_findCut {d p e : α → ℕ} {A : α → List (List ℤ)} {b u : α → List ℤ}
    (hd : IsPolyTime d) (hp : IsPolyTime p) (he : IsPolyTime e) (hA : IsPolyTime A)
    (hb : IsPolyTime b) (hu : IsPolyTime u) (pd : Polynomial ℕ)
    (hdb : ∀ a, d a ≤ pd.eval (bitEncode a).length) (pp : Polynomial ℕ)
    (hpb : ∀ a, p a ≤ pp.eval (bitEncode a).length) :
    IsPolyTime fun a => findCut (d a) (p a) (e a) (A a) (b a) (u a) := by
  simpa only [Function.comp_def, List.length_replicate] using
    IsPolyTime.comp (polyProd (polyUnary hd pd hdb)
      (polyProd (polyUnary hp pp hpb) (polyProd he (polyProd hA (polyProd hb hu))))) polyU_findCut

-- The matrix–vector product `(∑_{j < d} Q_ij c_j)_{i < d}` is polynomial-time, for polynomially
-- bounded `d`.
private theorem isPolyTime_mulVecD {d : α → ℕ} {Q : α → List (List ℤ)} {c : α → List ℤ}
    (hd : IsPolyTime d) (hQ : IsPolyTime Q) (hc : IsPolyTime c) (pd : Polynomial ℕ)
    (hdb : ∀ a, d a ≤ pd.eval (bitEncode a).length) :
    IsPolyTime fun a => mulVecD (d a) (Q a) (c a) := by
  simpa only [Function.comp_def, List.length_replicate] using
    IsPolyTime.comp (polyProd (polyUnary hd pd hdb) (polyProd hQ hc)) polyU_mulVecD

-- The rounded matrix update is polynomial-time, for polynomially bounded `d` and `p`.
private theorem isPolyTime_nextMatrixD {d p : α → ℕ} {Q : α → List (List ℤ)} {bv : α → List ℤ}
    (hd : IsPolyTime d) (hp : IsPolyTime p) (hQ : IsPolyTime Q) (hbv : IsPolyTime bv)
    (pd : Polynomial ℕ) (hdb : ∀ a, d a ≤ pd.eval (bitEncode a).length) (pp : Polynomial ℕ)
    (hpb : ∀ a, p a ≤ pp.eval (bitEncode a).length) :
    IsPolyTime fun a => nextMatrixD (d a) (p a) (Q a) (bv a) := by
  simpa only [Function.comp_def, List.length_replicate] using
    IsPolyTime.comp (polyProd (polyUnary hd pd hdb)
      (polyProd (polyUnary hp pp hpb) (polyProd hQ hbv))) polyU_nextMatrixD

-- The test that every entry of a state lies in `[-B, B]` is polynomial-time, for polynomially
-- bounded `d`.
private theorem isPolyTime_stateOK {d : α → ℕ} {B : α → ℤ} {u : α → List ℤ} {Q : α → List (List ℤ)}
    (hd : IsPolyTime d) (hB : IsPolyTime B) (hu : IsPolyTime u) (hQ : IsPolyTime Q)
    (pd : Polynomial ℕ) (hdb : ∀ a, d a ≤ pd.eval (bitEncode a).length) :
    IsPolyTime fun a => stateOK (d a) (B a) (u a) (Q a) := by
  simpa only [Function.comp_def, List.length_replicate] using
    IsPolyTime.comp (polyProd (polyUnary hd pd hdb) (polyProd hB (polyProd hu hQ))) polyU_stateOK

-- The rounded central cut (new centre and new matrix) is polynomial-time, for polynomially
-- bounded `d` and `p`.
private theorem isPolyTime_cutStep {d p : α → ℕ} {u c : α → List ℤ} {Q : α → List (List ℤ)}
    (hd : IsPolyTime d) (hp : IsPolyTime p) (hu : IsPolyTime u) (hQ : IsPolyTime Q)
    (hc : IsPolyTime c) (pd : Polynomial ℕ) (hdb : ∀ a, d a ≤ pd.eval (bitEncode a).length)
    (pp : Polynomial ℕ) (hpb : ∀ a, p a ≤ pp.eval (bitEncode a).length) :
    IsPolyTime fun a => cutStep (d a) (p a) (u a) (Q a) (c a) := by
  have hw := isPolyTime_mulVecD hd hQ hc pd hdb
  have hbv := isPolyTime_cutDir hd hp hw (isPolyTime_cutRoot hd hp hc hw pd hdb pp hpb) pd hdb
    pp hpb
  exact polyProd (isPolyTime_nextCenterD hd hu hbv pd hdb)
    (isPolyTime_nextMatrixD hd hp hQ hbv pd hdb pp hpb)

/-- **One step of the ellipsoid method is polynomial-time.** Let $\alpha$ be a polynomial-time
decodable type (one can test in polynomial time whether a bit string encodes an element of $\alpha$,
and bring it to the canonical encoding of that element). Let the following functions of
$a \in \alpha$ be computable in polynomial time, that is, by a Turing machine whose running time on
the canonical binary encoding of the input is bounded by a polynomial in the length $|a|$ of that
encoding: natural numbers $d$ (the dimension), $p$ (the precision) and $e$ (the slack exponent), an
integer $B$ (the box bound), a list of integer rows $A_r$ with integer right-hand sides $b_r$, and a
state. A state consists of an acceptance flag, integers $u_i$ and integers $Q_{ij}$ ($i, j < d$),
which stand for the centre $x = 2^{-p} u$ and the matrix $2^{-p} Q$ of the current ellipsoid;
entries beyond the end of a list count as $0$. Suppose that $d(a) \le q_d(|a|)$ and
$p(a) \le q_p(|a|)$ for every $a$, for polynomials $q_d$ and $q_p$ with natural coefficients. Then
the map sending $a$ to the state after one step is computable in polynomial time.

The step keeps a state whose flag is set. Otherwise, if the centre satisfies every relaxed
inequality $\sum_{j < d} A_{rj} x_j \le b_r + 2^{-e}$, it sets the flag. Otherwise let $c$ be the
first row whose relaxed inequality fails, $w = Q c$, $h = \max(1, \lfloor \sqrt{2^p \max(0,
c^{\mathsf T} w)} \rfloor)$ and $g_i = \lfloor 2^p w_i / h \rfloor$; the candidate centre has
entries $u_i - \lfloor g_i / (d + 1) \rfloor$ and the candidate matrix has entries $\lfloor d^2
((d + 1) 2^p Q_{ij} - 2 g_i g_j) / ((d^2 - 1)(d + 1) 2^p) \rfloor$. The step moves to the candidate
when all its entries lie in $[-B, B]$, and keeps the state otherwise. -/
theorem isPolyTime_step {d p e : α → ℕ} {B : α → ℤ} {A : α → List (List ℤ)} {b : α → List ℤ}
    {s : α → Bool × List ℤ × List (List ℤ)} (hd : IsPolyTime d) (hp : IsPolyTime p)
    (he : IsPolyTime e) (hB : IsPolyTime B) (hA : IsPolyTime A) (hb : IsPolyTime b)
    (hs : IsPolyTime s) (pd : Polynomial ℕ) (hdb : ∀ a, d a ≤ pd.eval (bitEncode a).length)
    (pp : Polynomial ℕ) (hpb : ∀ a, p a ≤ pp.eval (bitEncode a).length) :
    IsPolyTime fun a => step (d a) (p a) (e a) (B a) (A a) (b a) (s a) := by
  have hfc := isPolyTime_findCut hd hp he hA hb (polyFst (polySnd hs)) pd hdb pp hpb
  have hcs := isPolyTime_cutStep hd hp (polyFst (polySnd hs)) (polySnd (polySnd hs))
    (polySnd hfc) pd hdb pp hpb
  exact polyIf (polyFst hs) hs (polyIf (polyFst hfc)
    (polyIf (isPolyTime_stateOK hd hB (polyFst hcs) (polySnd hcs) pd hdb)
      (polyProd (isPolyTime_const false) (polyProd (polyFst hcs) (polySnd hcs))) hs)
    (polyProd (isPolyTime_const true) (polyProd (polyFst (polySnd hs)) (polySnd (polySnd hs)))))

end Step

/-! ### The instance size parameters -/

private theorem size_foldl_max_le {l : List (ℕ × Bool)} {acc K : ℕ} (hacc : acc.size ≤ K)
    (hl : ∀ x ∈ l, x.1.size ≤ K) : (l.foldl (fun a x => max a x.1) acc).size ≤ K :=
  foldl_inv (fun s => s.size ≤ K) _ l acc hacc fun s x hx hs => by
    rcases le_total s x.1 with h | h
    · rw [max_eq_right h]; exact hl x hx
    · rw [max_eq_left h]; exact hs

private theorem size_foldl_rows_le {rows : List (List (ℕ × Bool))} {acc K : ℕ}
    (hacc : acc.size ≤ K) (h : ∀ row ∈ rows, ∀ x ∈ row, x.1.size ≤ K) :
    (rows.foldl (fun acc row => row.foldl (fun a x => max a x.1) acc) acc).size ≤ K :=
  foldl_inv (fun s => s.size ≤ K) _ rows acc hacc fun _ row hrow hs =>
    size_foldl_max_le hs (h row hrow)

private theorem size_maxMag_le (i : List (List (ℕ × Bool)) × List (ℕ × Bool)) :
    (maxMag i).size ≤ (bitEncode i).length := by
  have h1 : (bitEncode i.1).length ≤ (bitEncode i).length := by
    rw [length_bitEncode_prod i]; omega
  have h2 : (bitEncode i.2).length ≤ (bitEncode i).length := by
    rw [length_bitEncode_prod i]; omega
  refine size_foldl_rows_le (size_foldl_max_le (by simp)
    fun x hx => (size_fst_le_of_mem hx).trans h2) fun row hrow x hx => ?_
  have := length_bitEncode_le_of_mem hrow
  have := size_fst_le_of_mem hx
  omega

-- The running maximum over one row, from a given start.
private theorem polyRowMax :
    IsPolyTime fun t : Bool × ℕ × List (ℕ × Bool) => t.2.2.foldl (fun a x => max a x.1) t.2.1 :=
  polyFoldl (c := fun _ => false) (l := fun t : Bool × ℕ × List (ℕ × Bool) => t.2.2)
    (init := fun t => t.2.1) (f := fun s : Bool × ℕ × (ℕ × Bool) => max s.2.1 s.2.2.1)
    (isPolyTime_const false) (polySnd (polySnd isPolyTime_id)) (polyFst (polySnd isPolyTime_id))
    (polyMaxNat (polyFst (polySnd isPolyTime_id)) (polyFst (polySnd (polySnd isPolyTime_id))))
    Polynomial.X fun t j _ => by
      rw [MetaMathlibExt.BinaryNatEncoding.length_bitEncode, Polynomial.eval_X]
      have h1 : t.2.1.size ≤ (bitEncode t).length := by
        simp only [length_bitEncode_prod, MetaMathlibExt.BinaryNatEncoding.length_bitEncode]; omega
      have h2 : (bitEncode t.2.2).length ≤ (bitEncode t).length := by
        simp only [length_bitEncode_prod]; omega
      exact size_foldl_max_le h1 fun x hx => (size_fst_le_of_mem (List.mem_of_mem_take hx)).trans h2

private theorem polyMaxMag : IsPolyTime maxMag := by
  have hinit := IsPolyTime.comp
    (g := fun t : Bool × ℕ × List (ℕ × Bool) => t.2.2.foldl (fun a x => max a x.1) t.2.1)
    (polyProd (isPolyTime_const false) (polyProd (isPolyTime_const 0)
      (polySnd (isPolyTime_id (α := List (List (ℕ × Bool)) × List (ℕ × Bool)))))) polyRowMax
  simp only [Function.comp_def, id] at hinit
  have h := polyFoldl (c := fun _ => false)
    (l := fun i : List (List (ℕ × Bool)) × List (ℕ × Bool) => i.1)
    (init := fun i => i.2.foldl (fun a x => max a x.1) 0)
    (f := fun t : Bool × ℕ × List (ℕ × Bool) => t.2.2.foldl (fun a x => max a x.1) t.2.1)
    (isPolyTime_const false) (polyFst isPolyTime_id) hinit polyRowMax Polynomial.X fun i j _ => by
      rw [MetaMathlibExt.BinaryNatEncoding.length_bitEncode, Polynomial.eval_X]
      have h1 : (bitEncode i.1).length ≤ (bitEncode i).length := by
        rw [length_bitEncode_prod i]; omega
      have h2 : (bitEncode i.2).length ≤ (bitEncode i).length := by
        rw [length_bitEncode_prod i]; omega
      refine size_foldl_rows_le (size_foldl_max_le (by simp)
        fun x hx => (size_fst_le_of_mem hx).trans h2) fun row hrow x hx => ?_
      have := length_bitEncode_le_of_mem (List.mem_of_mem_take hrow)
      have := size_fst_le_of_mem hx
      omega
  exact h

private theorem polyWellFormed : IsPolyTime wellFormed :=
  polyAnd (polyListAll (c := fun i : List (List (ℕ × Bool)) × List (ℕ × Bool) =>
        (i.1.getD 0 []).length) (l := fun i => i.1)
      (g := fun t : ℕ × List (ℕ × Bool) => decide (t.2.length = t.1))
      (polyListLength
          (polyListGetD (polyFst isPolyTime_id) (isPolyTime_const 0) (isPolyTime_const [])))
      (polyFst isPolyTime_id)
          (polyEqNat (polyListLength (polySnd isPolyTime_id)) (polyFst isPolyTime_id)))
    (polyEqNat (polyListLength (polySnd isPolyTime_id)) (polyListLength (polyFst isPolyTime_id)))

section Instance

variable {α : Type} [BitstringEncoding α]

-- The largest magnitude in an instance is polynomial-time.
private theorem isPolyTime_maxMag {i : α → List (List (ℕ × Bool)) × List (ℕ × Bool)}
    (hi : IsPolyTime i) : IsPolyTime fun a => maxMag (i a) :=
  IsPolyTime.comp hi polyMaxMag

-- The well-formedness test of an instance is polynomial-time.
private theorem isPolyTime_wellFormed {i : α → List (List (ℕ × Bool)) × List (ℕ × Bool)}
    (hi : IsPolyTime i) : IsPolyTime fun a => wellFormed (i a) :=
  IsPolyTime.comp hi polyWellFormed

/-! ### The loop -/

/-- **The ellipsoid method is polynomial-time.** Let $\alpha$ be a polynomial-time decodable type
(one can test in polynomial time whether a bit string encodes an element of $\alpha$, and bring it
to the canonical encoding of that element). Let a list of integer rows $A$, a list of integer
right-hand sides $b$ and natural numbers $d$, $m$ and $\beta$ be functions of $a \in \alpha$ that
are computable in polynomial time, that is, by a Turing machine whose running time on the canonical
binary encoding of the input is bounded by a polynomial in the length $|a|$ of that encoding, and
let $d(a) + m(a) + \beta(a) \le q(|a|)$ for every $a$, for a polynomial $q$ with natural
coefficients. Then the map sending $a$ to the answer of the ellipsoid method on the system
$A x \le b$ in dimension $d$, with $m$ inequalities and size parameter $\beta$, is computable in
polynomial time.

The method uses the exponents $\sigma = s (s + m + 2 \beta + 1) + d + 1$ with $s = 2 d + m$,
$e = m (m + d + 2 \beta + 2) + m + 1$, $\rho = e + d + \beta$, the number of steps
$N = 8 d^2 (\sigma + \rho + 1)$, $\tau = 2 N + 2 \sigma + d + 2$ and the precision
$p = 4 (\tau + \rho) + N + 2 d + 20$. Starting from the ball of radius $2^{\sigma}$ around the
origin, stored at precision $p$, it performs $N$ steps: a step that finds the centre satisfying
every relaxed inequality $\sum_j A_{rj} x_j \le b_r + 2^{-e}$ accepts, and otherwise the method
applies the rounded central cut along the first violated inequality, keeping the current ellipsoid
when the new one has an entry outside $[-2^{\tau + p}, 2^{\tau + p}]$. The answer is whether some
step accepted. With $L = d + m + \beta$ the number of steps is at most $232 (L + 1)^4$, and every
state the method visits consists of $d + d^2$ integers of absolute value at most $2^{\tau + p}$,
where $\tau + p + 1 \le 3000 (L + 1)^4$; so every state has encoding length polynomial in $|a|$.

Source: [M. Grötschel, L. Lovász, A. Schrijver, *Geometric Algorithms and Combinatorial
Optimization* (§3.2, Lemma (3.2.8) and the remark after it, p. 88)][grotschel1988geometric]. -/
theorem isPolyTime_ellipsoidDecide [Decodable α] {A : α → List (List ℤ)} {b : α → List ℤ}
    {d m β : α → ℕ}
    (hA : IsPolyTime A) (hb : IsPolyTime b) (hd : IsPolyTime d) (hm : IsPolyTime m)
    (hβ : IsPolyTime β) (pL : Polynomial ℕ)
    (hL : ∀ a, d a + m a + β a ≤ pL.eval (bitEncode a).length) :
    IsPolyTime fun a => ellipsoidDecide (A a) (b a) (d a) (m a) (β a) := by
  have hdb : ∀ a, d a ≤ pL.eval (bitEncode a).length := fun a => by have := hL a; omega
  have h4 : ∀ (c : ℕ) (f : α → ℕ), (∀ a, f a ≤ c * (d a + m a + β a + 1) ^ 4) →
      ∀ a, f a ≤ (Polynomial.C c * (pL + 1) ^ 4).eval (bitEncode a).length := by
    intro c f hf a
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_one]
    exact (hf a).trans (by have := hL a; gcongr)
  have hP := isPolyTime_precision hd hm hβ
  have hPb := h4 2400 _ fun a => precision_le (d a) (m a) (β a)
  have hτPb := h4 3000 (fun a => boxExp (d a) (m a) (β a) + precision (d a) (m a) (β a))
    fun a => by have := boxExp_add_precision_le (d a) (m a) (β a); omega
  have hσPb := h4 3000
    (fun a => 2 * boundExp (d a) (m a) (β a) + precision (d a) (m a) (β a)) fun a => by
      have := boxExp_add_precision_le (d a) (m a) (β a)
      have : 2 * boundExp (d a) (m a) (β a) ≤ boxExp (d a) (m a) (β a) := by
        unfold boxExp; omega
      omega
  have hkb := h4 232 _ fun a => iterCount_le (d a) (m a) (β a)
  have hctx := polyProd (polyUnary hd pL hdb) (polyProd (polyUnary hP _ hPb)
    (polyProd (isPolyTime_slackExp hd hm hβ)
      (polyProd (isPolyTime_pow2 (polyAddNat (isPolyTime_boxExp hd hm hβ) hP) _ hτPb)
        (polyProd hA hb))))
  have hinit := isPolyTime_initState hd
    (polyAddNat (polyMulNat (isPolyTime_const 2) (isPolyTime_boundExp hd hm hβ)) hP) pL hdb _ hσPb
  have hstep : IsPolyTime fun t : (List Bool × List Bool × ℕ × ℤ × List (List ℤ) × List ℤ) ×
      Bool × List ℤ × List (List ℤ) =>
      step t.1.1.length t.1.2.1.length t.1.2.2.1 t.1.2.2.2.1 t.1.2.2.2.2.1 t.1.2.2.2.2.2 t.2 :=
    isPolyTime_step (polyListLength (polyFst (polyFst isPolyTime_id)))
      (polyListLength (polyFst (polySnd (polyFst isPolyTime_id))))
      (polyFst (polySnd (polySnd (polyFst isPolyTime_id))))
      (polyFst (polySnd (polySnd (polySnd (polyFst isPolyTime_id)))))
      (polyFst (polySnd (polySnd (polySnd (polySnd (polyFst isPolyTime_id))))))
      (polySnd (polySnd (polySnd (polySnd (polySnd (polyFst isPolyTime_id))))))
      (polySnd isPolyTime_id) Polynomial.X (fun t => by len_le t.1.1) Polynomial.X
      (fun t => by len_le t.1.2.1)
  -- Every state: `d` coordinates and `d²` matrix entries in `[-2^(τ+p), 2^(τ+p)]`.
  have h := polyIterate hctx hinit (isPolyTime_iterCount hd hm hβ) hstep _ hkb
    (Polynomial.C 4 +
      Polynomial.C 2 * (pL * (Polynomial.C 2 * (Polynomial.C 3000 * (pL + 1) ^ 4 +
        Polynomial.C 3) + 1)) +
      pL * (Polynomial.C 2 * (pL * (Polynomial.C 2 * (Polynomial.C 3000 * (pL + 1) ^ 4 +
        Polynomial.C 3) + 1)) + 1)) (fun a j _ => by
      simp only [List.length_replicate]
      refine (length_bitEncode_state_le
        (ellipsoidDecide_state_bound (A a) (b a) (d a) (m a) (β a) j)).trans ?_
      have hd' := hdb a
      have hk : boxExp (d a) (m a) (β a) + precision (d a) (m a) (β a) + 4 ≤
          3000 * (pL.eval (bitEncode a).length + 1) ^ 4 + 3 := by
        have h1 := boxExp_add_precision_le (d a) (m a) (β a)
        have h2 : (d a + m a + β a + 1) ^ 4 ≤ (pL.eval (bitEncode a).length + 1) ^ 4 := by
          have := hL a; gcongr
        omega
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_one]
      gcongr)
  simpa only [ellipsoidDecide, List.length_replicate] using polyFst h

end Instance

/-! ### The decision procedure -/

/-- **Khachiyan's ellipsoid method runs in polynomial time.** The decision procedure of Khachiyan's
ellipsoid method for the feasibility of a system $A x \le b$ of linear inequalities with integer
data is computable in polynomial time, that is, by a Turing machine whose running time on the
canonical binary encoding of the instance is bounded by a polynomial in the length of that encoding.
An instance is a list of rows, each a list of magnitude–sign pairs, together with a list of
magnitude–sign pairs for the right-hand side; a pair $(k, s)$ of a natural number $k$ and a boolean
$s$ stands for the integer $k$ if $s$ is true and $-k$ otherwise. The procedure accepts exactly when
every row has the length $n$ of the first row, there is one right-hand side per row, and the
ellipsoid method accepts the system with each row padded by two zero entries, in dimension
$d = n + 2$, with $m$ the number of rows and $\beta$ the bit length of $K + 1$, where $K$ is the
largest magnitude in the instance.

Source: [M. Grötschel, L. Lovász, A. Schrijver, *Geometric Algorithms and Combinatorial
Optimization* (§3.2, Lemma (3.2.8) and the remark after it, p. 88)][grotschel1988geometric]; the
polynomial-time feasibility test is credited to L. G. Khachiyan (1979) in [M. Grötschel, L. Lovász,
A. Schrijver, *Geometric Algorithms and Combinatorial Optimization* (Chapter 3 introduction,
p. 64)][grotschel1988geometric]. -/
theorem isPolyTime_lpAlgo : IsPolyTime lpAlgo := by
  have hrows : IsPolyTime fun i : List (List (ℕ × Bool)) × List (ℕ × Bool) =>
      i.1.map fun row => row.map decodeInt ++ [0, 0] :=
    polyListMap (c := fun _ => false) (l := fun i : List (List (ℕ × Bool)) × List (ℕ × Bool) => i.1)
      (g := fun t : Bool × List (ℕ × Bool) => t.2.map decodeInt ++ [0, 0]) (isPolyTime_const false)
      (polyFst isPolyTime_id)
      (polyListAppend (polyListMap (c := fun _ => false)
        (l := fun t : Bool × List (ℕ × Bool) => t.2)
        (g := fun s : Bool × (ℕ × Bool) => decodeInt s.2)
        (isPolyTime_const false) (polySnd isPolyTime_id)
            (isPolyTime_decodeInt (polySnd isPolyTime_id)))
        (isPolyTime_const [0, 0]))
  have hrhs : IsPolyTime fun i : List (List (ℕ × Bool)) × List (ℕ × Bool) => i.2.map decodeInt :=
    polyListMap (c := fun _ => false) (l := fun i : List (List (ℕ × Bool)) × List (ℕ × Bool) => i.2)
      (g := fun s : Bool × (ℕ × Bool) => decodeInt s.2) (isPolyTime_const false)
          (polySnd isPolyTime_id)
      (isPolyTime_decodeInt (polySnd isPolyTime_id))
  have hd : IsPolyTime fun i : List (List (ℕ × Bool)) × List (ℕ × Bool) =>
      (i.1.getD 0 []).length + 2 :=
    polyAddNat
        (polyListLength
            (polyListGetD (polyFst isPolyTime_id) (isPolyTime_const 0) (isPolyTime_const [])))
      (isPolyTime_const 2)
  have hβ : IsPolyTime fun i : List (List (ℕ × Bool)) × List (ℕ × Bool) =>
      Nat.size (maxMag i + 1) :=
    polySizeNat (polyAddNat (isPolyTime_maxMag isPolyTime_id) (isPolyTime_const 1))
  refine polyAnd (isPolyTime_wellFormed isPolyTime_id) (isPolyTime_ellipsoidDecide hrows hrhs hd
    (polyListLength (polyFst isPolyTime_id)) hβ (Polynomial.C 3 * Polynomial.X + Polynomial.C 4)
    fun i => ?_)
  have h1 : (bitEncode i.1).length ≤ (bitEncode i).length := by
    rw [length_bitEncode_prod i]; omega
  have h2 := length_bitEncode_getD_le i.1 0 []
  have h3 := length_le_length_bitEncode (i.1.getD 0 [])
  have h4 := length_le_length_bitEncode i.1
  have h5 := size_add_le (maxMag i) 1
  have h6 := size_maxMag_le i
  simp only [bitEncode_nil, List.length_nil, Nat.size_one] at h2 h5
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

end Cslib.Algorithms.Lean.LinearProgramming.Khachiyan
