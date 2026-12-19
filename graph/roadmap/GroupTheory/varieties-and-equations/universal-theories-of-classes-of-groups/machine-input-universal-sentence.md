# The universal sentence attached to a machine input

**Definition (Kharlampovich, Myasnikov and Sapir, relation G8 and proof of Theorem 6.1).** Take as data a finite group presentation $G=\langle\mathbf{x}\mid r=1\ (r\in R)\rangle$, with finite generator list $\mathbf{x}$ and a specified finite list $R$ of words in those generators and their inverses. Fix an integer $N\ge1$ and distinguish generators $s_0,\dots,s_N$ for the states and generators $a_j,a_j',A_j$ for $1\le j\le4$. Here $a_j$ encodes an increment of counter $j$, $a_j'$ is its companion generator, and $A_j$ marks counter $j$.

For words $f,g$, write $f^g=g^{-1}fg$. For $1\le j\le4$ define the following operations on a word $f$:

$$
f\ast a_j=f^{-1}f^{a_j}(f^{a_j^{-1}})^{-1}f^{(a_j')^{-1}},\qquad f\ast A_j=f^{-1}A_j^{-1}fA_j.
$$

Apply successive operations from left to right. For an integer $k\ge0$, the notation $\ast a_j^{(k)}$ means $k$ successive applications of $\ast a_j$, with no operation when $k=0$.

For an integer $\epsilon\ge0$, the input has starting state $1$ and counter values $(\epsilon,0,1,0)$. Its word is

$$
w(\epsilon)=s_1\ast a_1^{(\epsilon)}\ast A_1\ast A_2\ast a_3\ast A_3\ast A_4.
$$

Let $\mathbf{y}$ be a list of variables in correspondence with $\mathbf{x}$. For a word $v$ in the generators, $v(\mathbf{y})$ denotes the term obtained by substituting those variables for the generators. The universal sentence attached to the input is

$$
\sigma_\epsilon=\forall\mathbf{y}\;\left(\left(\bigwedge_{r\in R}r(\mathbf{y})=1\right)\to w(\epsilon)(\mathbf{y})=1\right).
$$

The conjunction is true when $R$ is empty. With the presentation and distinguished generators fixed, the sentence can be computed from $\epsilon$ by expanding the indicated repetitions.

## Depends on

- [The first-order language of groups](../../../Logic/model-theory/first-order-language-of-groups/group-language.md)

## Sources

- O. Kharlampovich, A. Myasnikov and M. Sapir, “Algorithmically complex residually finite groups”, Bulletin of Mathematical Sciences 7 (2017), no. 2, 309–352, https://doi.org/10.1007/s13373-017-0103-z; arXiv:1204.6506v5, Section 4.1 (p. 19) for the generator indexing, relation G8 and Theorem 4.3(b) (p. 20) for the word operations, and the proof of Theorem 6.1 (pp. 28–29) for the input word and its universal closure.
