# Value tree of a higher-order recursion scheme

Let $G=(N,\Sigma,R,S)$ be a deterministic higher-order recursion scheme, and let $\bot$ be a fresh nullary symbol. Let $D_\iota$ consist of the finite and infinite ordered trees over $\Sigma\cup\{\bot\}$. A tree has a prefix-closed set of addresses consisting of finite sequences of positive integers and containing the empty address. A node at address $a$ labelled by a symbol of arity $m$ has exactly the children at addresses $ai$ for $1\le i\le m$, where $ai$ appends $i$ to $a$. Order the trees by $t\sqsubseteq u$ if every address in $t$ occurs in $u$ and the labels agree at every address of $t$ not labelled $\bot$.

For an arrow type $\sigma\to\tau$, let $D_{\sigma\to\tau}$ be the set of monotone functions $D_\sigma\to D_\tau$ preserving suprema of nonempty directed sets, ordered by comparison at every argument. A nonempty set is directed if every pair of its elements has an upper bound in the set. A valuation $\alpha$ assigns each nonterminal an element of the domain of its type; valuations are ordered by comparison at each nonterminal.

Define the rule-evaluation map $U_G$ on valuations as follows. For the rule $F=\lambda x_1\cdots x_n.\,t_F$, the component $U_G(\alpha)(F)$ takes the parameter values one at a time and returns the interpretation of $t_F$. Interpret parameters by the given values, nonterminals by $\alpha$, terminals by the corresponding tree constructors taking their children in order, and application by function evaluation. For $n=0$ the component is the interpretation of $t_F$ itself. If $\alpha_*$ is the least fixed point of $U_G$, the value tree is $\operatorname{BT}(G)=\alpha_*(S)$.

## Depends on

- [Simple types over the tree sort](simple-types-over-tree-sort.md)
- [Deterministic higher-order recursion scheme](higher-order-recursion-scheme.md)

## Proof depends on

None.

## Sources

- J. Jochems, "Reducing Higher-Order Recursion Scheme Equivalence to Coinductive Higher-Order Constrained Horn Clauses", Proceedings of the 8th Workshop on Horn Clauses for Verification and Synthesis (HCVS 2021), EPTCS 344 (2021), doi:10.4204/EPTCS.344.4, Section 2.2 and Section 2.2.1, pp. 41–42 (tree order and least-fixed-point definition following Lemma 2.5).
