# Higher-order models and satisfaction

A Σ-model is a Σ-evaluation together with a map from the domain of truth values to true and false under which the logical constants behave as negation, disjunction and universal quantification.

**Definition.** Let $\Sigma$ be a [higher-order signature](higher-order-signatures-and-sentences.md) and $(\mathcal D, @, \mathcal E)$ a [Σ-evaluation](evaluations-of-higher-order-terms.md). Fix two truth values $\mathsf T \neq \mathsf F$. A *Σ-valuation* is a function $\upsilon\colon \mathcal D_o \to \{\mathsf T, \mathsf F\}$ such that, for all $a, b \in \mathcal D_o$, every type $\alpha$ and every $f \in \mathcal D_{\alpha \to o}$:

- $\upsilon(\mathcal E(\neg) @ a) = \mathsf T$ if and only if $\upsilon(a) = \mathsf F$;
- $\upsilon(\mathcal E(\vee) @ a @ b) = \mathsf T$ if and only if $\upsilon(a) = \mathsf T$ or $\upsilon(b) = \mathsf T$;
- $\upsilon(\mathcal E(\Pi^\alpha) @ f) = \mathsf T$ if and only if $\upsilon(f @ c) = \mathsf T$ for every $c \in \mathcal D_\alpha$.

A *Σ-model* is a quadruple $\mathcal M = (\mathcal D, @, \mathcal E, \upsilon)$ of a Σ-evaluation and a Σ-valuation for it.

**Satisfaction.** An assignment $\varphi$ *satisfies* a proposition $A$ in $\mathcal M$, written $\mathcal M \models_\varphi A$, if $\upsilon(\mathcal E_\varphi(A)) = \mathsf T$. A proposition is *valid* in $\mathcal M$, $\mathcal M \models A$, if every assignment satisfies it; for a sentence this does not depend on the assignment. $\mathcal M$ is a model of a set $\Phi$ of sentences, $\mathcal M \models \Phi$, if $\mathcal M \models A$ for every $A \in \Phi$.

## Depends on

- [Higher-order signatures and sentences](higher-order-signatures-and-sentences.md)
- [Evaluations of higher-order terms](evaluations-of-higher-order-terms.md)

## Proof depends on

None.

## Sources

- C. Benzmüller, C. E. Brown and M. Kohlhase, "Higher-order semantics and extensionality", *Journal of Symbolic Logic* 69(4) (2004), 1027–1088, <https://doi.org/10.2178/jsl/1102022211>, read in the copy on the third author's page, <https://kwarc.info/people/mkohlhase/papers/jslbbk04.pdf>: Definition 3.40 with Figure 2 (p. 1044, the properties of the logical operators) and Definition 3.41 (pp. 1044–1045, Σ-valuations, Σ-models and satisfaction; primitive equality is not in the signature here).
