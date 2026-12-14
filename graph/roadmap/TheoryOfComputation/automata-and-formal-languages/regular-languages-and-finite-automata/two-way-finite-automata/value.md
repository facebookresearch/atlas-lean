# Value

Coordinate $i$ of the signed sum of the weight vectors along the run: the sum, over the run's
steps, of entry $i$ of the weight vector that the step's edge selects from the table `weights`,
where an out-of-range table index or coordinate counts as $0$. All lookups are in bounds for legal
runs of valid machines. The sum over the empty path is the zero vector.
