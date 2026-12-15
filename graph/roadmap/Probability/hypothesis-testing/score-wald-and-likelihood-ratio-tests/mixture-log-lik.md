# Log-likelihood of a finite mixture

For independent observations $x_1, \dots, x_n$, the
log-likelihood of the finite mixture with proportions $w_k$, component likelihoods $f$ and class
parameters $\theta_k$ is $\ell = \sum_{h} \log \bigl(\sum_k w_k f(\theta_k, x_h)\bigr)$ (Lean's
`Real.log`, with $\log 0 = 0$ and $\log x = \log |x|$).

## Sources

- S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of Adaptive Molecular Evolution Under Models of Codon Substitution", third paragraph, and Protocol, "Site Models With Heterogeneous ω Across Sites" (log-likelihood values of the site models).
