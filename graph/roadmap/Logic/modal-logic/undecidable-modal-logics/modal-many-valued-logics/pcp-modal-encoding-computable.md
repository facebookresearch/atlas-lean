# The three-variable modal encoding of Post correspondence is computable

**Lemma (Vidal, §3, Theorem 3.2, p. 1586).** Let $P=((x_1,y_1),\ldots,(x_n,y_n))$ be a numerical Post correspondence instance, a finite list of pairs of numbers in base $s\ge 2$ indexed by $1\le i\le n$. One can compute finite formula syntax for its premise set $\Gamma_P$ and conclusion $\varphi_P$ in Vidal’s encoding. The only propositional variables are $x,y,z$.

**Proof.** From each input pair $(x_i,y_i)$, compute the base-$s$ digit lengths $|x_i|$ and $|y_i|$, then the natural numbers $s^{|x_i|}$ and $s^{|y_i|}$. In the encoding below, juxtaposition denotes monoidal product, $\leftrightarrow$ denotes bi-implication, and $\Box$ and $\Diamond$ are the box and diamond modalities. A formula power is finite syntax: use the constant $1$ for exponent zero and the base formula itself for exponent one, and for each further step multiply the previous formula by the base formula.

Construct the tile premise by forming the disjunct for each index and joining the resulting finite list:

$$
\bigvee_{i=1}^n\bigl((x\leftrightarrow (\Box x)^{s^{|x_i|}}z^{x_i})\wedge(y\leftrightarrow (\Box y)^{s^{|y_i|}}z^{y_i})\bigr).
$$

The other premises are fixed: include $\neg\Box 0\to(\Box p\leftrightarrow\Diamond p)$ for each $p\in\{x,y,z\}$, and include $\neg\Box 0\to(z\leftrightarrow\Box z)$. The conclusion is the fixed formula $\varphi_P=(x\leftrightarrow y)^2\to((x\to xz)\vee z)$. These steps terminate and introduce no other propositional variables.

## Depends on

- [Three-variable modal encoding of a Post correspondence instance](pcp-modal-encoding.md)
- [Many-valued modal formula](modal-formula.md)

## Sources

- A. Vidal, [“Undecidability and non-axiomatizability of modal many-valued logics”](https://doi.org/10.1017/jsl.2022.32), *Journal of Symbolic Logic* 87(4):1576–1605 (2022), published edition, §2, Definition 2.7 and the preceding base-$s$ concatenation convention (p. 1585); §3, Theorem 3.2 and the displayed encoding, clauses (1)–(3) and the conclusion (p. 1586).
