# Blueprints, their models and model graphs

A blueprint presents a space of directed labeled graphs by states, generators that each have an initial state and a set of possible final states, and relations between words of generators; its models assign states to words consistently with the generators and the relations, and each model has a model graph.

**Blueprints.** A *blueprint* $\Gamma = (M, S, \mathfrak{i}, \mathfrak{t}, R)$ consists of a nonempty set $M$ of *states*, a nonempty set $S$ of *generators*, maps $\mathfrak{i}\colon S \to M$ and $\mathfrak{t}\colon S \to \mathcal{P}(M) \setminus \{\varnothing\}$ giving the *initial state* and the nonempty set of *possible final states* of each generator, and a set $R$ of *relations*, pairs $(u, v)$ of words $u, v \in S^*$. For a nonempty word $w = w_1 \cdots w_n$, $\mathfrak{i}(w) = \mathfrak{i}(w_1)$ and $\mathfrak{t}(w) = \mathfrak{t}(w_n)$. The blueprint is *finitely generated* when $M$ and $S$ are finite, and *finitely presented* when $M$, $S$ and $R$ are finite.

**Words.** A word $w = w_1 \cdots w_n \in S^*$ is *$\Gamma$-consistent* if it is empty or $\mathfrak{i}(w_{i+1}) \in \mathfrak{t}(w_i)$ for every $i \in \{1, \dots, n-1\}$. Two $\Gamma$-consistent words $u$ and $v$ are *$\Gamma$-similar* if $u = xwy$ and $v = xw'y$ for some relation $(w, w') \in R$ and words $x, y \in S^*$, and *$\Gamma$-equivalent* if they are equivalent for the equivalence relation that $\Gamma$-similarity generates; $\underline{w}_\Gamma$ denotes the class of a consistent word $w$.

**Models.** A map $\varphi\colon S^* \to M \cup \{\varnothing\}$ is *$\Gamma$-consistent* if $\varphi(\varepsilon) \in M$ and, for all $w \in S^*$ and $s \in S$, $\varphi(ws) \in \mathfrak{t}(s)$ when $\mathfrak{i}(s) = \varphi(w)$ and $\varphi(ws) = \varnothing$ otherwise. Its *support* is $\mathrm{supp}(\varphi) = \{w \in S^* : \varphi(w) \in M\}$, a set of $\Gamma$-consistent words. A *$\Gamma$-model* is a $\Gamma$-consistent map $\varphi$ with $\varphi(u) = \varphi(v)$ for every pair of $\Gamma$-equivalent words $u, v \in \mathrm{supp}(\varphi)$, and $\mathcal{M}(\Gamma)$ is the set of $\Gamma$-models. The *model graph* $G(\Gamma, \varphi)$ of a model $\varphi$ is the directed graph with edges labeled by generators whose vertices are the classes $\underline{w}_\Gamma$ of the words $w \in \mathrm{supp}(\varphi)$ and whose edges are the triples $(\underline{w}_\Gamma, \underline{ws}_\Gamma, s)$ with $w \in \mathrm{supp}(\varphi)$, $s \in S$ and $\mathfrak{i}(s) = \varphi(w)$.

**Topology and dynamics.** For a finitely generated blueprint, $\mathcal{M}(\Gamma)$ carries the topology induced by the product of the discrete topologies on $(M \cup \{\varnothing\})^{S^*}$: a sequence $\varphi_n$ converges to $\varphi$ when for every word $w$, $\varphi_n(w) = \varphi(w)$ for all large $n$. The monoid $S^*$ acts partially on the right by $(\varphi \cdot w)(u) = \varphi(wu)$, defined when $w \in \mathrm{supp}(\varphi)$. The *orbit* of $\varphi$ is $\{\varphi \cdot w : w \in \mathrm{supp}(\varphi)\}$, and $\varphi$ is *dense* if its orbit is dense in $\mathcal{M}(\Gamma)$. The blueprint is *transitive* if some model is dense, and *minimal* if every model is dense.

## Depends on

None.

## Proof depends on

None.

## Sources

- S. Barbieri and N. Bitar, "A general framework for quasi-isometries in symbolic dynamics beyond groups", *Journal of Modern Dynamics* 22:417–467, 2026, doi:10.3934/jmd.2026011; read in arXiv:2504.05194v2, with the numbering of that version: Section 2 (Blueprints), Definitions 2.1 to 2.3 with the model graph after them, and Section 2.1 (Topology and dynamics of the model space) with Definition 2.11.
