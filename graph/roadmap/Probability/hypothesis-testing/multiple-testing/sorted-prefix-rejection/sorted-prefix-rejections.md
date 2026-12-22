# Sorted-prefix rejection set

Let $\mathrm{LIS}_1, \dots, \mathrm{LIS}_L$ be real numbers
attached to $L$ hypotheses $H_1, \dots, H_L$ (in applications, their local indices of significance,
the posterior probabilities that they are null), and let $\alpha$ be a level. Rank the values
increasingly, $\mathrm{LIS}_{(1)} \le \dots \le \mathrm{LIS}_{(L)}$, tied values in increasing order
of their index, with hypotheses $H_{(1)}, \dots, H_{(L)}$. The rejection set is
$\{H_{(1)}, \dots, H_{(l)}\}$, where $l$ is the largest $i$ with $1 \le i \le L$ and
$\frac1i \sum_{j=1}^{i} \mathrm{LIS}_{(j)} \le \alpha$, and it is empty when there is no such $i$.

## Sources

- J. Xiao, W. Zhu and J. Guo, *BMC Bioinformatics* 14 (2013), 282, Methods, the pooled FDR control procedure, Steps 2 and 3, where the procedure is stated for the plug-in local indices of significance of all regions of all chromosomes; here the values are any real numbers, and the order of tied values is fixed here.
