/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.List.Basic

/-!
# Encoding letters by process-tagged operation pairs

The encoding of words over an alphabet by matching invocation and response symbols of one of two
processes, used to reduce Post's Correspondence Problem to correctness under quiescent sequential
consistency.

## References

* [B. Dongol and R. M. Hierons, *Decidability and complexity for quiescent consistency and its
  variations*][dongol2015decidability]
-/

public section

namespace Cslib.Distributed.QuiescentConsistency

/-- **Encoding letters by process-tagged operation pairs.** Let $\Gamma$ be an alphabet (finite
on the page; the definition does not use finiteness). For each letter $a \in \Gamma$ and process
$p \in \{1, 2\}$, here `p : Fin 2` with process $1$ as `0` and process $2$ as `1`, the
invocation symbol $i_{p,a}$ is `(p, a, true)` and its matching response symbol $r_{p,a}$ is
`(p, a, false)`; both are owned by process $p$, their first component, and different choices of
process, letter, or invocation versus response give different symbols. `letterPairEncoding p`
is the map $E_p$ on finite words over $\Gamma$ that replaces each letter $a$, in order, with
$i_{p,a} r_{p,a}$; the empty word is sent to the empty word.

Source: [B. Dongol and R. M. Hierons, *Decidability and complexity for quiescent consistency and
its variations* (§8.1, the mapping to sequences of events, pp. 20–21)][dongol2015decidability],
published in Inform. and Comput. 257 (2017), 1–21 (not read; unverified). -/
def letterPairEncoding {Γ : Type*} (p : Fin 2) (w : List Γ) : List (Fin 2 × Γ × Bool) :=
  w.flatMap fun a => [(p, a, true), (p, a, false)]

/-- **Unfolding the letter-pair encoding.** For a process $p \in \{1, 2\}$ and a finite word
$w = a_1 a_2 \cdots a_k$ over $\Gamma$, $E_p(w) = i_{p,a_1} r_{p,a_1} i_{p,a_2} r_{p,a_2} \cdots
i_{p,a_k} r_{p,a_k}$; in particular $E_p$ sends the empty word to the empty word.

Source: derived here. -/
theorem letterPairEncoding_eq {Γ : Type*} (p : Fin 2) (w : List Γ) :
    letterPairEncoding p w = w.flatMap fun a => [(p, a, true), (p, a, false)] := by
  unfold letterPairEncoding
  rfl

end Cslib.Distributed.QuiescentConsistency
