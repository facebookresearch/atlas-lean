# BC± characterizes unary polynomial-time functions

A function $g:\mathbb N\to\mathbb N$ is computable by a Turing machine in time polynomial in the bit length of its input **if and only if** it is definable in $\mathrm{BC}^{\pm}$ as $g(n:)$, with one normal input and no safe inputs. Both input and output use binary numerals, with zero represented by the empty word. “Unary” refers to the number of arguments, not to the encoding.

For soundness the interpretation gives a closed light affine term of type $\mathrm{BINT}\multimap §^k\mathrm{BINT}$ for some fixed $k$. Polynomial-time normalization computes its numeric value. Conversely, fix a machine computing $g$ with a polynomial clock $p$. For each input $n$, the all-ones word $f_p(n:)$ clocks the safe iteration of the machine transition on the padded initial configuration. The output is

$$
g(n)=\operatorname{extract}\bigl(\operatorname{iterate}(f_p(n:):\operatorname{init}(n:)):\bigr).
$$

## Depends on

- [Linear safe recursion: the algebras BC⁻ and BC±](linear-safe-recursion-algebras.md)
- [Polynomial-time computable functions](../is-poly-time.md)

## Proof depends on

- [Light affine interpretation of the two extra BC± constructs](light-affine-interpretation-of-bc-plus-minus.md)
- [Polynomial-time normalization in light affine logic](light-affine-polynomial-time-normalization.md)
- [Polynomial clocks measured by binary input length](binary-length-polynomial-clocks.md)
- [A clock-padded initial configuration in BC±](clock-padded-initial-configuration.md)
- [Iterating a machine transition by linear safe recursion](linear-safe-iteration-of-machine-transitions.md)
- [Extracting binary output from a final machine configuration](extracting-a-binary-output-from-a-configuration.md)

## Sources

- [A. S. Murawski and C.-H. L. Ong, *On an interpretation of safe recursion in light affine logic*, Theoretical Computer Science 318 (2004), 197–223](https://ora.ox.ac.uk/objects/uuid:1ecaf989-a3be-4dd6-9255-c5f3679209e4), Theorem 13 (p. 211); Section 5.1 for soundness; Sections 5.2–5.8, especially the complete simulation in Section 5.8 (p. 217).
