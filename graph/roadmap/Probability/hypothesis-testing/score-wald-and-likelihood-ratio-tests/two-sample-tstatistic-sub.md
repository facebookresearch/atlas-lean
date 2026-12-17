# Two Sample TStatistic sub

For any real vectors `x, r` of length `m` and `y, s` of length `n`, the zero-contrast
pooled statistic on `x−r,y−s` is `((x̄−ȳ)−(r̄−s̄))/√((V(x,y)+V(r,s)−2C)(1/m+1/n))`,
where `V` is the pooled variance and `C=pooledCov(x,r,y,s)`. Zero standard error gives zero.
