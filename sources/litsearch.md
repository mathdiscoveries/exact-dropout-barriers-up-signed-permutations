# Prior work

The searches ran on 2026-12-27 on arXiv, DataCite, Google Scholar, CORE, OEIS and the web. No list of this
kind is complete.

## Dropout in linear networks

- Poorya Mianjy, Raman Arora, *On Dropout and Nuclear Norm Regularization*, https://arxiv.org/abs/1905.11887.
  Theorems 2.6 and 2.7 relate deep dropout to a convex envelope and describe the global optimum under an
  eigengap condition. The identity target does not satisfy the gap condition at finite positive regularization.
- Poorya Mianjy, Raman Arora, Rene Vidal, *On the Implicit Bias of Dropout*, https://arxiv.org/abs/1806.09777.
  Linear networks with one hidden layer.
- Poorya Mianjy, *Algorithmic Heuristics in Deep Learning: Regularization and Robustness*, thesis,
  https://www.cs.jhu.edu/~raman/Publications_files/poorya_thesis.pdf. Conditions under which the dropout
  regularizer is a trace norm penalty.
- Liu Ziyin, Botao Li, Xiangming Meng, *Exact Solutions of a Deep Linear Network*, NeurIPS 2022. The label is
  one-dimensional.
- Raman Arora, Peter Bartlett, Poorya Mianjy, Nathan Srebro, *Dropout: Explicit Forms and Capacity Control*,
  https://arxiv.org/abs/2003.03397.
- Jacopo Cavazza, Pietro Morerio, Benjamin Haeffele, Connor Lane, Vittorio Murino, Rene Vidal, *Dropout as a
  Low-Rank Regularizer for Matrix Factorization*, https://arxiv.org/abs/1710.05092. Two factors.
- Ambar Pal, Connor Lane, René Vidal, Benjamin D. Haeffele, *On the Regularization Properties of Structured
  Dropout*, https://arxiv.org/abs/1910.14186. One hidden layer.
- Albert Senen-Cerda, Jaron Sanders, *Asymptotic Convergence Rate of Dropout on Shallow Linear Neural Networks*.
  Shallow linear networks.

## Frames

- Jameson Cahill, Dustin G. Mixon, Nate Strawn, *Connectivity and Irreducibility of Algebraic Varieties of
  Finite Unit Norm Tight Frames*, https://epubs.siam.org/doi/10.1137/16M1068773. Theorem 1.2: the space of `N`
  unit norm vectors in `ℝ^d` that form a tight frame is path connected for `d >= 2` and `N >= d + 2`. This
  concerns the single factors `F_j` of the families `E_r`.
- Jameson Cahill, Matthew Fickus, Dustin G. Mixon, Miriam J. Poteet, Nathaniel K. Strawn, *Constructing finite
  frames of a given spectrum and set of lengths*, https://arxiv.org/abs/1106.0921. All frames whose frame
  operator has a prescribed spectrum.

## Landscapes and connectivity

- Rohith Kuditipudi, Xiang Wang, Holden Lee, Yi Zhang, Zhiyuan Li, Wei Hu, Sanjeev Arora, Rong Ge, *Explaining
  Landscape Connectivity of Low-cost Solutions for Multilayer Nets*, NeurIPS 2019. Paths between solutions that
  are stable under dropout or noise.
- Quynh Nguyen, *On Connected Sublevel Sets in Deep Learning*, PMLR 97. Over-parameterized networks with
  piecewise linear activations.
- Po Chen, Rujun Jiang, Peng Wang, *A Complete Loss Landscape Analysis of Regularized Deep Matrix
  Factorization*, https://arxiv.org/abs/2506.20344. The penalty is on the squared norms of the single weights.
- El Mehdi Achour, François Malgouyres, Sébastien Gerchinovitz, *The loss landscape of deep linear neural
  networks: a second-order analysis*, https://arxiv.org/abs/2107.13289. The square loss without masks.
- Matthew Trager, Kathlén Kohn, Joan Bruna, *Pure and Spurious Critical Points: a Geometric Study of Linear
  Networks*, https://arxiv.org/abs/1910.01671.
- Daniel Kunin, Jonathan M. Bloom, Aleksandrina Goeva, Cotton Seed, *Loss Landscapes of Regularized Linear
  Autoencoders*, https://arxiv.org/abs/1901.08168.
- Björn Ladewig, Ibrahim Talha Ersoy, Karoline Wiesner, *Cascading Through the Hierarchy: Regularizer-Induced
  Feature Detection as Phase Transitions in Deep Linear Neural Networks*, https://arxiv.org/abs/2608.06597.
  Phase transitions under weight penalties.
- Joydeep Chakravarty, Diksha Jain, Ioanna Kourkoulou, Alexander Maloney, *Landau theory of regularized neural
  networks: critical exponents and initialization*, https://arxiv.org/abs/2612.27377.
- Liu Ziyin, Masahito Ueda, *Zeroth, first, and second-order phase transitions in deep neural networks*,
  https://journals.aps.org/prresearch/abstract/10.1103/PhysRevResearch.5.043243.
- Samuel K. Ainsworth, Jonathan Hayase, Siddhartha Srinivasa, *Git Re-Basin: Merging Models modulo Permutation
  Symmetries*, https://arxiv.org/abs/2209.04836. Permuting the units of one model to match another.
- Tiankai Xie, Caleb Geniesse, Jiaqing Chen, Yaoqing Yang, Dmitriy Morozov, Michael W. Mahoney, Ross
  Maciejewski, Gunther H. Weber, *Evaluating Loss Landscapes from a Topology Perspective*,
  https://arxiv.org/abs/2411.09807, and Tiankai Xie, Jiaqing Chen, Yaoqing Yang, Caleb Geniesse, Ge Shi, Ajinkya
  Chaudhari, John Kevin Cava, Michael W. Mahoney, Talita Perciano, Gunther H. Weber, Ross Maciejewski,
  *LossLens: Diagnostics for Machine Learning through Loss Landscape Visual Analytics*,
  https://arxiv.org/abs/2412.13321. Topological summaries of computed landscapes.

## Tools

- Michel Coste, *An Introduction to Semialgebraic Geometry*, Theorems 2.3 and 3.12. The written proof uses
  projections and triangulations of semialgebraic sets to turn connectedness into paths.
- Ky Fan, *On a Theorem of Weyl Concerning Eigenvalues of Linear Transformations I*,
  https://doi.org/10.1073/pnas.35.11.652. The maximum principle for the sum of the `q` largest eigenvalues,
  which the Lean proof uses and proves for the matrices that it needs.
- Alfred Horn, *Doubly Stochastic Matrices and the Diagonal of a Rotation Matrix*,
  https://doi.org/10.2307/2372705. The diagonals of real symmetric matrices with given eigenvalues. The families
  `E_r` need the case of a constant diagonal, which the written proof and the Lean proof show directly.

## Our earlier work

These works study other questions. The first five contain parts of the statements 1 and 2 for the identity target.
None of them is public yet.

- *Exact rank-one trapping from small starts in deep linear networks with weak or strong dropout* and *Rank-one
  trapping outside stretched-exponentially short scale intervals for all positive dropout rates*: the loss `R_1`
  of the family `E_1`, for `n_j >= d`.
- *The exact range of singular-value jumps at a prescribed rank transition in deep linear dropout*: the existence
  of global minimizers, for equal widths `m >= d` and one common variance.
- *Stable recovery of the target spectrum from optimal rank transitions in deep linear dropout*: the existence
  of global minimizers, for widths `n_j >= d` and any variances.
- *Local minima of deep linear dropout can skip only the next-to-largest rank*: the loss and the rank of `E_r`,
  and the threshold `B_r < 1`, for variances `a_j = n_j / B` with a common number `B`.
- *The exponent at which Schatten-norm steepest descent on deep linear networks attains its speed limit*:
  inequality (0.1) of its written proof contains the product bound behind (4).
