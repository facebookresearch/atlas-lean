# The infinite Post correspondence problem is undecidable for instances of size $n + 6$

Undecidability of termination for a semi-Thue system with $n$ rules whose sides are nonempty transfers to the
infinite Post correspondence problem for instances whose domain alphabet has $n + 6$ letters.

**Lemma (Halava and Harju).** If the termination problem is undecidable for a semi-Thue system $T$ with $n$
rules whose [sides are nonempty](../string-rewriting-systems/nonempty-rules.md), then the
[infinite Post correspondence problem](the-infinite-post-correspondence-problem.md) is undecidable for instances
of size $n + 6$.

The size of an instance $(h, g)$ with $h, g : A^* \to B^*$ is the number of letters of its domain alphabet $A$.
The instances that establish the lemma are the
[instances built from $T$ and an input word](the-size-n-plus-six-instance-of-a-semi-thue-syst.md), whose target
alphabet $B = \{a, b, d, \#\}$ has four letters; the input word of the termination problem becomes the parameter
$u$ of the instance, and the
[binary coding](../string-rewriting-systems/binary-coding-preserves-termination.md) brings $T$ to the form the
construction needs, keeping its number of rules and its nonempty sides.

## Depends on

- [The infinite Post correspondence problem](the-infinite-post-correspondence-problem.md)
- [Termination of a semi-Thue system on a word](../string-rewriting-systems/termination-of-a-semi-thue-system.md)
- [Rewriting systems with nonempty sides](../string-rewriting-systems/nonempty-rules.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Binary coding of a semi-Thue system preserves termination](../string-rewriting-systems/binary-coding-preserves-termination.md)
- [The size-$(n+6)$ instance built from a semi-Thue system](the-size-n-plus-six-instance-of-a-semi-thue-syst.md)
- [Infinite solutions of the size-$(n+6)$ instance and infinite derivations](infinite-solutions-of-the-size-n-plus-six-instan.md)

## Remarks

The source's claims beyond the statement above.

"Lemma 2. If the termination problem is undecidable for a semi–Thue system $T$ with $n$ rules, then the
$\omega$PCP is undecidable for instances of size $n + 6$." (Lemma 2, p. 555). The source states it for every
$n$-rule system; this page states it for systems whose rules have nonempty sides, which is what the construction
in its proof covers: the image $h(t_i)$ deletes a leading $d$ from $\ell_{d^2}(v_i)$, and a rule with an empty
left side would give $g(t_i) = \varepsilon$, so that the letter $t_i$ repeated for ever would be an infinite
solution whatever $T$ does from $u$.

## Sources

- V. Halava and T. Harju, "Undecidability of infinite Post correspondence problem for instances of size 9", *RAIRO – Theoretical Informatics and Applications* 40(4):551–557, 2006, doi:10.1051/ita:2006039: Lemma 2 and its proof, and Section 1 (the size of an instance). Read in the open-access copy https://www.numdam.org/item/10.1051/ita:2006039.pdf (the published version).
