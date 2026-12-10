# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Lee’s conjecture on invertibility of multispecies long-range swap reduction operators

## Original statement

    Let $N\ge 1$ be the number of species and $n\ge 2$ the number of particles. Set $W=\{1,\ldots,N\}^n$ and choose a parameter $\mu_a\in[0,1]$ for each species $a$. Define two real $N^2\times N^2$ matrices $B$ and $B'$ with rows $\pi=(\pi_1,\pi_2)$ and columns $\nu=(\nu_1,\nu_2)$ indexed by pairs of species:
    $$
    B_{\pi,\nu}=\begin{cases}
    \mu_a & \pi=\nu=(a,a),\\
    1 & \pi=(\nu_2,\nu_1),\ \nu_1<\nu_2,\\
    0 & \text{otherwise},
    \end{cases}
    \qquad
    B'_{\pi,\nu}=\begin{cases}
    1-\mu_a & \pi=\nu=(a,a),\\
    1 & \pi=(\nu_2,\nu_1),\ \nu_1>\nu_2,\\
    0 & \text{otherwise}.
    \end{cases}
    $$
    For a block beginning at position $j$, put
    $$
    \mathcal B_i=I_N^{\otimes(j+i-2)}\otimes B\otimes I_N^{\otimes(n-j-i)},\qquad
    \mathcal B'_i=I_N^{\otimes(j+i-2)}\otimes B'\otimes I_N^{\otimes(n-j-i)}
    $$
    when $1\le i\le n-j$. These are real matrices indexed by $W$; they act at positions $j+i-1,j+i$ (numbered from $1$). Starting from $\mathfrak A_0=I_{N^n}$, recursively define
    $$
    \mathfrak A_k=I_{N^n}-\mathcal B_{k+1}\mathfrak A_{k-1}^{-1}\mathcal B'_k\qquad(k\ge1).
    $$
    Prove that for every $N,n,j,k$ with $N\ge1$, $n\ge2$, $j\ge1$, $k\ge0$, and $j+k+1\le n$, and every $\mu\in[0,1]^N$, the recursion is well-defined through step $k$ and $\mathfrak A_k$ is invertible.

## Source or original work

    Eunghyun Lee, Integrability of Multispecies Long-Range Swap Models with Species-Dependent Interpolation, arXiv:2604.12136v1 (13 April 2026), DOI 10.1088/1742-5468/ae80b5. Remark 3.1, p. 18 (PDF p. 18), immediately after Eq. (28). The local matrices are defined in Eq. (7), p. 10, and their embeddings in Lemma 3.4, Eq. (26), p. 17.

## Definitions and assumptions

    The parameters are independent real numbers in the closed interval $[0,1]$. The matrix indices comprise all words of length $n$ over $N$ species, so all species compositions are included. In Lean the labels and positions use zero-based finite types $\mathrm{Fin}(N)$ and $\mathrm{Fin}(n)$. At a legal adjacent pair, the only potentially nonzero entry in a row is the column obtained by swapping the two adjacent labels. The target uses Mathlib's total matrix inverse and asserts that every legal $\mathfrak A_k$ is a unit. Since the quantifier covers every earlier index, this also gives all the inverse-existence conditions in the original recursion.
