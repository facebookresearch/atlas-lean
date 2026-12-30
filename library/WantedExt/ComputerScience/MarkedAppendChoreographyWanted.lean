/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Languages.Choreographies.GlobalCalculus

@[expose] public section

namespace WantedExt.ComputerScience.MarkedAppendChoreographyWanted

open Cslib Cslib.Mech Cslib.GlobalCalculus

/-- **The marked append choreography for binary Post correspondence.**
For a nonempty sequence $P=((s_i,t_i))_{i=1}^n$ of pairs of binary words, let
$h$ be the word homomorphism with $h(0)=00$ and $h(1)=01$, and put $c_i=1^i$.
The configuration is $(\sigma_P,W_1\mid\cdots\mid W_n\mid\operatorname{Append}_P)$.
The participants $A,B,A_1,\ldots,A_n$ are pairwise distinct. The distinct services
$a,b$ separate the index writers from the append loop. The two results at $A$ occupy
distinct addresses, and the two copies and the tag at $B$ occupy three distinct addresses.

Initially the results and copies contain $\epsilon$, and the tag contains $c_1$;
other store entries are unrestricted. Each $W_i$ repeatedly opens a session from
$A_i$ to $B$ on $a$ and sends $c_i$ to the tag. The append loop opens a session from
$A$ to $B$ on $b$ and copies both results to $B$ in order. It tests the tag against
$c_1,\ldots,c_{n-1}$ at $B$, using the first match and defaulting to $n$.
Writing $u,v$ for the two copies, branch $i$ sends $1\,u\,h(s_i)$ to the first result,
$v\,h(t_i)$ to the second, and $u\,h(s_i)$ to the first, all on that session, then repeats.

Reference: M. Carbone, D. Grohmann, T. T. Hildebrandt, and H. A. López,
“A Logic for Choreographies,” EPTCS 69 (2011), 29–43, doi:10.4204/EPTCS.69.3. -/
def_wanted markedAppendChoreography (m : ℕ)
    (P : Fin (m + 1) → List Bool × List Bool)
    (A B : ℕ) (writerAt : Fin (m + 1) → ℕ)
    (_hparticipants : (A :: B :: List.ofFn writerAt).Nodup)
    (a b : ℕ) (_hservices : a ≠ b)
    (str₁ str₂ tmp₁ tmp₂ r : ℕ)
    (_hresults : str₁ ≠ str₂) (_hscratch : [tmp₁, tmp₂, r].Nodup) :
    let V := (List Bool) ⊕ Bool
    let E := LocalStore ℕ V → Option V
    let ρ : Evaluation E V :=
      { eval := fun τ e => e τ
        bool := ⟨Sum.inr, @Sum.inr.inj (List Bool) Bool⟩
        decEq := inferInstance }
    let stateType {S : Type 1} (_ : LTS S Label) := S
    let wordAt (τ : LocalStore ℕ V) (x : ℕ) : Option (List Bool) :=
      match (τ x : Option V) with
      | some (.inl w) => some w
      | _ => none
    let literal (w : List Bool) : E := fun _ => some (.inl w)
    let copyWord (x : ℕ) : E := fun τ => (wordAt τ x).map Sum.inl
    let splice (u : List Bool) (x : ℕ) (v : List Bool) : E := fun τ =>
      (wordAt τ x).map (fun w => Sum.inl ((u ++ w) ++ v))
    let h (w : List Bool) : List Bool := w.flatMap fun bit => [false, bit]
    let tag (i : Fin (m + 1)) := List.replicate (i.val + 1) true
    let tagTest (i : Fin (m + 1)) : E := fun τ =>
      (wordAt τ r).map (fun w => Sum.inr (decide (w = tag i)))
    let writer (i : Fin (m + 1)) : Term E ℕ ℕ :=
      .mu (.init (writerAt i) B a
        (.com (writerAt i) B none (literal (tag i)) r (.var none)))
    -- Both names in a return branch are bound: the channel by the session
    -- initiation and the process variable by the surrounding append loop.
    let branch (i : Fin (m + 1)) : Term E (Option ℕ) (Option ℕ) :=
      let s := h (P i).1
      let t := h (P i).2
      .com B A none (splice [true] tmp₁ s) str₁
        (.com B A none (splice [] tmp₂ t) str₂
          (.com B A none (splice [] tmp₁ s) str₁ (.var none)))
    let earlier : List (Fin (m + 1)) := List.ofFn (fun j : Fin m => j.castSucc)
    let dispatch : Term E (Option ℕ) (Option ℕ) :=
      earlier.foldr (fun i next => .cond B (tagTest i) (branch i) next)
        (branch (Fin.last m))
    let appendLoop : Term E ℕ ℕ :=
      .mu (.init A B b
        (.com A B none (copyWord str₁) tmp₁
          (.com A B none (copyWord str₂) tmp₂ dispatch)))
    {q : stateType (lts ρ) //
      wordAt (q.1 A) str₁ = some [] ∧
      wordAt (q.1 A) str₂ = some [] ∧
      wordAt (q.1 B) tmp₁ = some [] ∧
      wordAt (q.1 B) tmp₂ = some [] ∧
      wordAt (q.1 B) r = some [true] ∧
      q.2 = (List.ofFn writer).foldr Term.par appendLoop}

end WantedExt.ComputerScience.MarkedAppendChoreographyWanted
