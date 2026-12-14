# Languages of linear context-free rewriting systems are semilinear and recognizable in polynomial time

The linear, non-erasing composition and context-free derivations of a linear context-free rewriting system give its languages two properties of context-free languages: semilinear letter counts and polynomial-time recognition.

**Theorem.** Let $G$ be a linear context-free rewriting system over $\Sigma$ with language $L(G)$.

1. *(Semilinearity.)* The Parikh image of $L(G)$ is a semilinear subset of $\mathbb N^{\Sigma}$. In fact $L(G)$ is letter-equivalent to a context-free language.
2. *(Recognition.)* Membership $w \in L(G)$ is decidable in time polynomial in $|w|$ for fixed $G$. More precisely, an alternating Turing machine accepts $L(G)$ in space $O(\log |w|)$, and every language accepted by an alternating Turing machine in logarithmic space is accepted by a deterministic Turing machine in polynomial time.

For semilinearity, write $\psi$ for Parikh vectors. Each rule $B \to f(B_1, \dots, B_r)$ satisfies $\psi(f(\bar x_1, \dots, \bar x_r)) = \sum_q \psi(\bar x_q) + c_f$, where $c_f$ counts the terminals introduced by $f$. The context-free grammar with productions $B \to B_1 \cdots B_r u_f$, where $\psi(u_f) = c_f$, is letter-equivalent to $G$, and Parikh's theorem applies.

For recognition, the machine represents each tuple component by a pair of input positions. These are $O(\log |w|)$ bits each, and the components are contiguous and non-overlapping. The machine guesses existentially a rule and a split of the components among the arguments, and checks the arguments universally.

## Depends on

- [Linear context-free rewriting system](linear-context-free-rewriting-system.md)
- [Parikh image of a language](../../context-free-closure-pumping-and-extensions/parikh-images-and-semilinear-sets/parikh-image.md)
- [Semilinear set of vectors](../../context-free-closure-pumping-and-extensions/parikh-images-and-semilinear-sets/is-semilinear.md)

## Proof depends on

- [Linear context-free rewriting system](linear-context-free-rewriting-system.md)
- [Parikh image of a language](../../context-free-closure-pumping-and-extensions/parikh-images-and-semilinear-sets/parikh-image.md)
- [Semilinear set of vectors](../../context-free-closure-pumping-and-extensions/parikh-images-and-semilinear-sets/is-semilinear.md)

## Expansion

Prove the correspondence between derivations of the constructed context-free grammar and Parikh vectors of derived tuples. Apply semilinearity of context-free Parikh images, then justify the alternating logarithmic-space recognition procedure and the deterministic polynomial-time simulation of alternating logarithmic-space machines.

## Sources

- K. Vijay-Shanker, D. J. Weir and A. K. Joshi, "Characterizing structural descriptions produced by various grammatical formalisms", in *Proceedings of the 25th Annual Meeting of the Association for Computational Linguistics (ACL 1987)*, 1987, 104–111, [doi:10.3115/981175.981190](https://doi.org/10.3115/981175.981190), [ACL Anthology P87-1015](https://aclanthology.org/P87-1015/). Section 4.2 (semilinearity of LCFRL's via a letter-equivalent context-free grammar and Parikh's theorem); Section 4.3 and 4.3.1–4.3.2 (logspace alternating Turing machine recognizer under the bounded-substring assumption of Section 4.3, and the inclusion, credited there to Chandra, Kozen and Stockmeyer, that a language accepted by an alternating Turing machine in logarithmic space is accepted by a deterministic Turing machine in polynomial time).
