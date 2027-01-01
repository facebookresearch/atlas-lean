# Horn entailment criterion for joint embedding

Let $\tau$ be a finite relational signature, and use structures with nonempty domains. A $\tau$-atom has the form $R(v_1,\ldots,v_r)$ for a relation symbol $R$ of arity $r$ in $\tau$ and variables $v_1,\ldots,v_r$ that may repeat. Equality atoms are excluded. A universal Horn sentence is a finite conjunction of universally closed implications $B\Rightarrow H$, where $B$ is a finite conjunction of atoms and $H$ is an atom or falsity $\bot$. An empty conjunction is true. For such a sentence $\Phi$, let $\operatorname{FinMod}_{\tau}(\Phi)$ be the class of finite $\tau$-structures satisfying $\Phi$. In an entailment $\Phi\models\theta$, the free variables of $\theta$ are universally quantified.

Let $\bar x$ and $\bar y$ be finite lists of distinct variable names with no name shared between the lists. Either list may be empty. For conjunctions of atoms $\varphi(\bar x)$ and $\psi(\bar x,\bar y)$, with variables drawn from the indicated lists, write $\psi(\bar x,\bar y)\leq_{\Phi}\varphi(\bar x)$ if, for every $H$ that is either $\bot$ or a $\tau$-atom using only variables from $\bar x$,

$$
\Phi\models(\psi\Rightarrow H)\quad\Longrightarrow\quad\Phi\models(\varphi\Rightarrow H).
$$

The class $\operatorname{FinMod}_{\tau}(\Phi)$ has the joint embedding property if and only if the following holds: for every pair of atom conjunctions $\varphi_1(\bar x_1)$ and $\varphi_2(\bar x_2)$ on disjoint variable lists, each realizable by an assignment in some model of $\Phi$, one has

$$
\varphi_1(\bar x_1)\land\varphi_2(\bar x_2)\leq_{\Phi}\varphi_1(\bar x_1).
$$

The two realizations need not be in the same model, and assignments need not be injective.

## Depends on

- [Joint embedding property](joint-embedding-property.md)

## Proof depends on

None.

## Sources

- Manuel Bodirsky, Jakub Rydval, and André Schrottenloher, "Universal Horn Sentences and the Joint Embedding Property", <https://arxiv.org/html/2104.11123v6>, Section 2 (relational atoms and universal Horn sentences) and Section 3, Definition 3 and Lemma 1.
