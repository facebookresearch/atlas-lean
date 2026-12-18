# Modal formula encoding a two-counter program

A two-counter program $M=(I_0,\ldots,I_T)$, with $T$ a nonnegative integer, has a halt instruction at index $T$. For $0\le t<T$, instruction $I_t$ is one of $\operatorname{zero}(i)$, $\operatorname{inc}(i)$, or $\operatorname{dec}(i,j)$, where $i\in\{0,1\}$ and $0\le j\le T$. The computation begins at instruction $0$ with both counters zero. A zero instruction sets counter $i$ to zero and advances to $t+1$; an increment instruction adds one to counter $i$ and advances to $t+1$. A decrement instruction subtracts one and advances to $t+1$ if counter $i$ is positive, and jumps to $j$ without changing either counter otherwise. In each case the other counter is unchanged. At halt, the configuration stays fixed thereafter.

In the product-frame language, set $c_i=p_i$ for $i\in\{0,1\}$ and $s_t=p_{t+2}$ for $0\le t\le T$. For a formula $\psi$, use the abbreviations

$$
\begin{aligned}
\exists_v\psi&=\psi\lor\Diamond_v\psi,\\
\forall_v\psi&=\neg\exists_v\neg\psi,\\
\Diamond_v^{=1}\psi&=(\psi\lor\Diamond_v\psi)\land\neg\Diamond_v(\psi\land\Diamond_v\psi).
\end{aligned}
$$

For $i\in\{0,1\}$, abbreviate the counter conditions by

$$
\begin{aligned}
Z_i&=\forall_v\Box_h\neg c_i,\\
A_i&=\Diamond_v^{=1}(\neg c_i\land\Diamond_h c_i)\land\forall_v(c_i\to\Box_h c_i),\\
B_i&=\Diamond_v^{=1}(c_i\land\Diamond_h\neg c_i)\land\forall_v(\neg c_i\to\Box_h\neg c_i),\\
F_i&=\forall_v(c_i\leftrightarrow\Diamond_h c_i).
\end{aligned}
$$

Define $\varphi_M$ to be the conjunction of the following four formulas and all the instruction conjuncts specified below. An empty conjunction is true.

$$
\begin{gathered}
s_0\land\forall_v\neg c_0\land\forall_v\neg c_1,\\
\forall_h\left(\left(\bigvee_{t=0}^{T}s_t\right)\land\bigwedge_{0\le t<t'\le T}\neg(s_t\land s_{t'})\right),\\
\bigwedge_{t=0}^{T}\forall_h(\Diamond_h s_t\to\Box_h s_t),\\
\bigwedge_{i=0}^{1}\forall_h\forall_v(\Diamond_h c_i\to\Box_h c_i).
\end{gathered}
$$

For each $0\le t<T$, include the conjunct corresponding to $I_t$, or both conjuncts in the decrement case:

$$
\begin{aligned}
\operatorname{zero}(i):\quad &\forall_h\bigl(s_t\to(\Diamond_h s_{t+1}\land Z_i\land F_{1-i})\bigr),\\
\operatorname{inc}(i):\quad &\forall_h\bigl(s_t\to(\Diamond_h s_{t+1}\land A_i\land F_{1-i})\bigr),\\
\operatorname{dec}(i,j):\quad &\forall_h\bigl((s_t\land\exists_v c_i)\to(\Diamond_h s_{t+1}\land B_i\land F_{1-i})\bigr),\\
&\forall_h\bigl((s_t\land\forall_v\neg c_i)\to(\Diamond_h s_j\land F_0\land F_1)\bigr).
\end{aligned}
$$

The halt instruction contributes no conjunct.

## Depends on

- [Product with a horizontal universal relation and a vertical difference relation](universal-difference-product-frame.md)

## Proof depends on

None.

## Sources

- C. Hampson and A. Kurucz, "On modal products with the logic of ‘elsewhere’", Advances in Modal Logic 9 (2012), pp. 339–347, http://www.aiml.net/volumes/volume9/Hampson-Kurucz.pdf, Section 2, proof of Theorem 2.1, pp. 341–343, including formulas (5)–(12).
