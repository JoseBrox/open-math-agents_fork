# Certified variational upper bound for the pyrochlore antiferromagnet

**Claim.** For the spin-1/2 nearest-neighbour Heisenberg Hamiltonian at J=1, the thermodynamic ground-state energy per site satisfies

$$-\frac34\le e_0\le -\frac{4712161377}{10^{10}}=-0.4712161377.$$

This is a one-sided improvement over the catalogue's stated proved upper bound $-(2+\sqrt{13})/12$, not a determination of the exact energy. No assertion of priority over every published or unpublished computation is made. The numerical dressed-hard-hexagon variational estimate of Schäfer, Placke, Benton and Moessner (PRL 131, 096702, 2023; arXiv:2210.07235) is more negative, but the certificate here uses no floating-point eigenvalues or extrapolation.

## Infinite-lattice geometry

Index the two diamond sublattices by $A(r),B(r)$, $r\in\mathbb Z^3$. With $e_j$ the three standard basis vectors and $e_0=0$, a diamond bond joins $A(r)$ to $B(r+e_j)$ for $j=0,1,2,3$. Its midpoint is a pyrochlore site $(r,j)$. Two distinct sites are neighbours precisely when their diamond bonds share an endpoint. This is the conventional diamond graph: take

$$A(r)=2(r_2+r_3,r_1+r_3,r_1+r_2),\qquad B(r)=A(r)-(1,1,1).$$

The four displacements of the bonds from an A site are the vertices of a regular tetrahedron centred at zero. The midpoint displacements for two different types have two components of absolute value 1 and one zero, modulo a translation by an A-lattice vector (even coordinates with half-sum even). A shortest nonzero midpoint displacement therefore has squared length 2, and can arise only when both nonzero components have their original signs or both are reversed. Those cases give a common A or a common B endpoint. Equal-type distinct sites are farther apart. Thus the adjacency check in `run.py` uses exactly the required nearest-neighbour edges.

Let $\Gamma$ be the subgroup of primitive translations with $r_2+r_3=0\pmod 6$, $r_1+r_3=0\pmod 4$, $r_1+r_2=0\pmod 4$. The quotient is represented by triples $(x,y,z)$ in $[0,6)\times[0,4)\times[0,4)$ of even coordinate sum. Indeed the inverse primitive-coordinate formula is $r=((y+z-x)/2,(x+z-y)/2,(x+y-z)/2)$, integral for exactly these triples. This gives 48 primitive cells and 192 midpoint-site orbits modulo $\Gamma$.

The 16 clusters in `CLUSTERS` are lifts to the infinite lattice, not vertices of a finite periodic graph. The program checks that their 192 distinct site orbits exhaust the quotient and that the *actual* induced nearest-neighbour graph of each lifted cluster has precisely the 16 listed edges. It follows that all their $\Gamma$-translates partition the infinite lattice without overlaps. Every cluster consists of two six-cycles joined by the four edges between $(0,1)$ and $(10,11)$. Each cluster has 12 spins; no periodic wraparound bond is inserted into the finite-cluster Hamiltonian.

## Explicit trial vector and exact energy

On the 12-spin cluster use the computational basis of bit strings of Hamming weight 6 (924 entries). Let $P_{ij}$ exchange the two spin labels. With $S=\sigma/2$, the spin-1/2 identity is $4\vec S_i\cdot\vec S_j=2P_{ij}-I$. Hence $M=4H_C=\sum_{\{i,j\}\in E_C}(2P_{ij}-I)$ is an integer matrix preserving that basis.

Let $v_0$ be the unnormalised product of singlets on pairs $(0,1),(2,3),\ldots,(10,11)$, i.e. each pair contributes $|01\rangle-|10\rangle$. Define the explicit integer vector

$$v=(16I-M)^{100}v_0.$$

The program computes it with integer operations. No convergence claim about a power method is needed: any nonzero vector is a valid trial state. The code checks nonzero norm, and evaluates the energy per spin exactly as $q=v^TMv/(48v^Tv)$. A second calculation using the sum of bond permutation expectation values verifies the numerator. The final inequality $q\le-4712161377/10^{10}$ is checked with exact rational arithmetic. The chosen upper endpoint is rounded upwards. There is no floating-point error allowance or statistical error bar.

The normalised vector $v/\|v\|$ has zero one-site spin expectations: it lies in the weight-six subspace (so $S^x,S^y$ have zero expectation), and is invariant under complementing all 12 bits. The initial six-singlet product has this invariance because six is even, and each bond swap commutes with the global bit flip. Consequently each $S^z$ expectation is also zero. The code checks the symmetry exactly.

## Passage to the thermodynamic limit

Take the tensor product of the above normalised vector on all the disjoint clusters. For a finite union of complete clusters, each intercluster bond has zero expected energy by the product-state factorisation and zero one-site spin expectations. The internal bonds contribute exactly 12q per cluster. Finite unions of the clusters translated over increasing boxes in the full-rank period subgroup form a van Hove sequence: each translated cluster is a fixed finite set, so boundary sites have surface-order growth while volume grows cubically. Equivalently, on ordinary cubic boxes keep the clusters lying completely inside and fill the remaining surface-order sites with arbitrary states; each affected bond has operator norm at most 3/4. The boundary energy per site tends to zero. Rayleigh's variational principle and the stipulated thermodynamic limit give $e_0\le q$.

For the lower endpoint, the six bonds of one tetrahedron have sum $\frac12(S_{\rm tot}^2-3I)\ge-3I/2$. Every bond is in one tetrahedron and there is half a tetrahedron per site. Omitting incomplete boundary tetrahedra affects only surface-order bonds, each of norm at most 3/4. Hence $e_0\ge-3/4$. This deliberately uses the elementary lower endpoint permitted by the verification contract rather than relying on any externally computed lower bound.

## Reproduction and scope

Run `python3 -I run.py` in this directory. The sole output is a JSON interval with exact rational strings. Python standard library only; no dependencies, network, randomness, or floating-point arithmetic. The three submission files are self-contained. This is a geometric cluster-product variational certificate; it does not invoke the asymptotic spectral-price theorem or a conjecture about tensor rank. The exact ground-state energy and a full priority audit remain open.

References: [problem and verification contract](https://lefttosolve.com/physics/p/ground-state-energy-spin-half-pyrochlore-heisenberg-antiferromagnet); [dressed hard-hexagon variational state](https://arxiv.org/abs/2210.07235); [bare-hexagon comparison](https://arxiv.org/abs/2509.13746).
