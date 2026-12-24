# Infinite forward paths or unequal square endpoints admit an expansion

Let $\mathcal I$ be an ALCQIO interpretation satisfying the geometric axioms of the domino encoding, and let $P,Q$ be distinct concept names outside its signature. A forward path starts at $o^{\mathcal I}$ and follows only $r_x$- or $r_y$-edges in their given direction; repeated elements are allowed. Suppose either there is an infinite forward path, or some element reached by a finite forward path (possibly of length zero) has both an $r_x$-then-$r_y$ path and an $r_y$-then-$r_x$ path with different endpoints. Then $P$ and $Q$ can be interpreted on the same domain, leaving the original names fixed, so that the following inclusions hold:

$$
\{o\}\sqsubseteq Q,
\qquad Q\sqsubseteq \exists r_x.Q\sqcup\exists r_y.Q\sqcup
\bigl((\exists r_x.\exists r_y.P)\sqcap(\exists r_y.\exists r_x.\neg P)\bigr).
$$

## Depends on

- [ALCQIO concepts](alcqio-concepts.md)
- [ALCQIO interpretations](alcqio-interpretations.md)
- [ALCQIO TBoxes](alcqio-tboxes.md)
- [Geometric axioms for the domino encoding](tiling-grid-geometry-axioms.md)

## Proof depends on

None.

## Sources

- C. Lutz, D. Walther and F. Wolter, “Conservative Extensions in Expressive Description Logics”, Proceedings of IJCAI 2007, pp. 453–458, https://ijcai.org/proceedings/2007/0071.pdf, §4, p. 458, second TBox and the following explanation of the assignments to its fresh concept names.
