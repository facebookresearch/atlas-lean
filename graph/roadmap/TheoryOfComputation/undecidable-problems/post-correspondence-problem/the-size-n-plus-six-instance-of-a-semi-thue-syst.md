# The size-$(n+6)$ instance built from a semi-Thue system

Let $T = (\{a, b\}, R)$ be a semi-Thue system whose $n$ rules $t_i = (u_i, v_i)$ have both sides in $(abb^*a)^*$,
as the binary coding of
[a three-rule semi-Thue system with an undecidable termination problem](../string-rewriting-systems/three-rule-semi-thue-undecidable-termination.md)
produces them, and let $u \in \{a, b\}^*$ be a word. The *instance built from $T$ and $u$* is the pair $(h, g)$ of
morphisms

$$h, g : A^* \to \{a, b, d, \#\}^*, \qquad A = \{a_1, a_2, b_1, b_2, d, \#\} \cup R ,$$

whose domain alphabet has $n + 6$ letters and which are given on letters by

$$
\begin{aligned}
h(x_1) &= dxd, & g(x_1) &= xdd, && x \in \{a, b\}, \\
h(x_2) &= ddx, & g(x_2) &= xdd, && x \in \{a, b\}, \\
h(t_i) &= d^{-1} \ell_{d^2}(v_i), & g(t_i) &= r_{d^2}(u_i), && t_i \in R, \\
h(d) &= \ell_{d^2}(u) \, dd\#d, & g(d) &= dd, & & \\
h(\#) &= dd\#d, & g(\#) &= \#dd . & &
\end{aligned}
$$

Here $\ell_{d^2}$ and $r_{d^2}$ are the [desynchronizing morphisms](desynchronizing-morphisms.md) for the word
$d^2$, and $d^{-1}w$ is the word $w$ with its first letter, which is $d$, deleted; in the special case
$v_i = \varepsilon$ the image $h(t_i)$ is defined to be $d$. The letter $d$ begins a solution and synchronizes the
two images, and $\#$ separates the words of a derivation.

The letters $a_1, b_1$ and $a_2, b_2$ are two indexed copies of $a, b$: they carry the same images under $g$ but
different ones under $h$, which is what forces a rule letter between consecutive separators
([Infinite solutions of the size-$(n+6)$ instance and infinite derivations](infinite-solutions-of-the-size-n-plus-six-instan.md)).

## Depends on

- [The infinite Post correspondence problem](the-infinite-post-correspondence-problem.md)
- [Left and right desynchronizing morphisms](desynchronizing-morphisms.md)
- [Termination of a semi-Thue system on a word](../string-rewriting-systems/termination-of-a-semi-thue-system.md)

## Proof depends on

None.

## Sources

- V. Halava and T. Harju, "Undecidability of infinite Post correspondence problem for instances of size 9", *RAIRO – Theoretical Informatics and Applications* 40(4):551–557, 2006, doi:10.1051/ita:2006039: the proof of Lemma 2 (the domain alphabet $A$, the five lines defining $h$ and $g$, the special case $v_i = \varepsilon$, and the roles of $d$ and $\#$) and Section 3 (the form $(abb^*a)^*$ of the encoded rules). Read in the open-access copy https://www.numdam.org/item/10.1051/ita:2006039.pdf (the published version).
