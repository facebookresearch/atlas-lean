# Mean tolerance as a weighted sum of interval means

**Lemma (Spearman, Section 3, p. 234).** Let $F$ be the cumulative distribution function of a probability distribution on $\mathbb{R}$ that gives full mass to the union of $n\ge 1$ pairwise disjoint bounded dose intervals $I_1,\dots,I_n$. Write $dF$ for the associated probability measure. For each $i=1,\dots,n$, define the interval mass $p_i=\int_{I_i}dF(x)$. For each $i$ with $p_i>0$, define the interval mean $m_i=p_i^{-1}\int_{I_i}x\,dF(x)$. Then the overall mean tolerance $\mu=\int_{\mathbb{R}}x\,dF(x)$ satisfies

$$\mu = \sum_{i:\,p_i>0} p_i m_i.$$

The $m_i$ are the actual interval means, before any replacement by midpoints.

## Sources

- C. Spearman, The method of 'right and wrong cases' ('constant stimuli') without Gauss's formulae, Br. J. Psychol. 2 (1908), 227–242, Section 3, p. 234, discussion preceding equation (a). <https://doi.org/10.1111/j.2044-8295.1908.tb00176.x>
