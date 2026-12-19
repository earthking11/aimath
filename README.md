# aimath — Original Research & Formalized Theorems in Euclidean and Arithmetic Tensor Geometry (Lean 4 Verified)

**基于 OpenAI “欧氏 / 算术张量几何（Euclidean & Arithmetic Tensor Geometry, ATG）” 的原创高维超球面交叉定理与数论形式化验证（零依赖纯 Lean 4 `v4.33.1`）**

[![DOI Universal](https://zenodo.org/badge/DOI/10.5281/zenodo.25320395.svg)](https://doi.org/10.5281/zenodo.25320395)
[![DOI Johnson](https://zenodo.org/badge/DOI/10.5281/zenodo.25317851.svg)](https://doi.org/10.5281/zenodo.25317851)
[![DOI Elliptope](https://zenodo.org/badge/DOI/10.5281/zenodo.25313109.svg)](https://doi.org/10.5281/zenodo.25313109)
[![DOI Hypercube](https://zenodo.org/badge/DOI/10.5281/zenodo.25311870.svg)](https://doi.org/10.5281/zenodo.25311870)
[![Lean 4](https://img.shields.io/badge/Lean-v4.33.1-blue.svg)](https://lean-lang.org/)
[![Axioms](https://img.shields.io/badge/Axioms-109%20Theorems%20Core%20Only-brightgreen.svg)](Check.lean)
[![Paper VI (Latest)](https://img.shields.io/badge/Paper%20VI-Sunflower%20Optimization%20PDF-gold.svg)](paper/sunflower_euclidean_optimization.pdf)
[![Paper V](https://img.shields.io/badge/Paper%20V-Goldbach%20%C3%97%20ATG%20Barriers%20PDF-crimson.svg)](paper/goldbach_tensor_barriers.pdf)
[![Paper IV](https://img.shields.io/badge/Paper%20IV-Dimension%20Collapse%20%26%202--Designs%20PDF-indigo.svg)](paper/dimension_collapse_and_designs.pdf)
[![Paper III](https://img.shields.io/badge/Paper%20III-Johnson%20Phase%20Transition%20PDF-teal.svg)](paper/johnson_phase_transition.pdf)
[![Paper II](https://img.shields.io/badge/Paper%20II-Antipodal%20Elliptope%20PDF-purple.svg)](paper/elliptope_crossing.pdf)
[![Paper I](https://img.shields.io/badge/Paper%20I-Hypercube%20Crossing%20PDF-red.svg)](paper/hypercube_crossing.pdf)
[![Appendix](https://img.shields.io/badge/Appendix-Effective%20ABC%20PDF-orange.svg)](paper/paper.pdf)

---

## 零、最新原创研究（Paper VI）：Erdős 问题 #20（向日葵猜想）的精确欧氏放置几何——交替正六边形最优点、平面 $O(r^3 \log r)$ 突破与 Part-II 锚点阶梯守恒律

> **100% 无条件原创研究（零 `abc`/ERH/Schanuel 依赖）**：直接切入 OpenAI 2026 年 11 月 24 日发布的向日葵预印本（*An exponential bound for sunflowers*，解决固定花瓣版 Erdős #20），在 Part I（平面与高维初等构造）与 Part II（多花瓣多数投票递推）两个层面同时给出严格定量突破与普适极值刻画：构造无根号**交替正六边形**将 $r=3$ 核心余量 $\rho$ 从 OpenAI 的 $1/129$ 推高至极限 $1/3$（扩大 **43 倍**）、有理最优点 $b/a=7/5$ 使指数效率提高 **30.7 倍**（距全维普适天花板 $1/72$ 仅差 3 倍）；对任意 $r \ge 4$ 用全锚点梯形抵消与最优中半带 $[1/4, 3/4]$ 将平面界从 $O(r^5)$ 压降至 **$O(r^3 \log r)$**（高维单纯形棱柱达 $\rho = \Theta(1/\log r)$）；并证明 Part II 的半维 $\pm 1$ 符号码锐化、球分离二次投影壁垒与**多层锚点阶梯守恒律**，从结构上精确刻画通往仍未解决的强版线性底数猜想 $B_r = O(r)$ 的核心障碍。

- 📄 **独立学术论文 PDF（作者：`liyunyi`，8 页 AMS 排版）**：[`paper/sunflower_euclidean_optimization.pdf`](paper/sunflower_euclidean_optimization.pdf)（源码见 [`paper/sunflower_euclidean_optimization.tex`](paper/sunflower_euclidean_optimization.tex)）
- 💻 **Lean 4 形式化源码**：[`ATG/SunflowerOptimization.lean`](ATG/SunflowerOptimization.lean)（3,032 行零依赖纯 Lean 4，19 条新核心定理，全量通过内核公理审计）

### 核心数学突破

1. **全维普适 3-组平均宽度权衡、$1/72$ 效率上限与 1 维不可能定理（Theorems 2.1–2.2）**：
   - 建立任意三闭区间的一维投影精确恒等式，经高斯方向积分推广至**任意维度 $\mathbb{R}^d$（$d \ge 1$）**：
     $$\rho + \frac{g_{AB} + g_{BC} + g_{CA}}{2} \;\le\; \frac{1}{2}, \qquad \mathcal{E}(A,B,C) = \frac{\rho}{g_{AB}^{-1} + g_{BC}^{-1} + g_{CA}^{-1}} \;\le\; \frac{1}{72}.$$
   - 严格证明 **1 维绝对不可能定理**（$d = 1$ 时非负间隙必迫使 $\rho \le 0$，证毕 $d \ge 2$ 严格必要）与**任意维度共同平移体四分之一上限**（$A=p_1+K, B=p_2+K, C=p_3+K \implies \rho < 1/4$）。
2. **$r = 3$ 平面交替正六边形与 $b/a = 7/5$ 唯一全局有理最优点（Proposition 3.1 & Theorem 3.2）**：
   - 先确立 OpenAI 居中矩形族的精确极限（$W < 4/3, \rho < 1/7$）；进而构造显式 6 顶点交替六边形 $(a,b,a,b,a,b)$，证明全部边长与三条远端长弦均精确等于 $a, b, a+b$（**零根号**），得 $\rho = \frac{b-a}{a+b} \to \frac{1}{3}$（**43 倍**于 OpenAI 的 $1/129$）、$g = \frac{2a-b}{3(a+b)}$，并由精确平方恒等式
     $$\frac{1}{216} - \mathcal{E}(a, b) \;=\; \frac{(5b - 7a)^2}{216(a + b)^2} \;\ge\; 0$$
     确立唯一全局效率最优点 $b/a = 7/5$（$\rho = 1/6,\; g = 1/12,\; \mathcal{E}^* = 1/216$，$\log_2|W| \le 216 C k$，指数较 OpenAI 缩减 **30.7 倍**）。
3. **任意 $r \ge 4$ 平面渐近突破：$O(r^5) \to O(r^3 \log r)$ 与单纯形棱柱（Lemma 4.1, Theorem 4.2 & Remark 4.3）**：
   - 证明中半带 $[1/4, 3/4]$ 唯一最大化 $2c(1-2c) \le 1/4$；将卫星对规则 $(Z_i, Z_j) \to A$ 改测全锚点端点 $T = \{(0,0), (0,1)\}$，使梯形半周长中的 $d_{ij}$ 精确抵消，取得 $\rho(r) = \frac{1}{40(r-3)+1} = \Theta(r^{-1})$ 与显式调和界 $\log_2|W| = O(k\,r^3 \log r)$（$r=100$ 时指数常数缩小 **1,967 倍**）；高维单纯形棱柱给出精确 Minkowski 间隙 $d - \frac{\sqrt{1+4t^2}-1}{2} > d - t^2$ 及 $\rho(r) = \Theta(1/\log r)$。
4. **Part II 半维符号码锐化、球分离二次投影壁垒与锚点阶梯守恒律（Theorems 5.1–5.3）**：
   - 用对径符号码 $v_i \in \{\pm 1\}^d$ 将 Lemma 9.1 维度减半、最优 $T = d$、间隙 $> 1$（$\mathrm{gap}/T$ 提升 $11.1\times$）；证明任意球分离配置的二次投影壁垒 $\frac{1}{2}\|x-y\|^2 + 2T\Delta - \Delta^2 \le 2T\langle x-y, w\rangle$ 与任意 $D$ 层锚点阶梯的精确守恒下界 $\frac{A_D}{\alpha_D} \ge \frac{A_0}{\alpha_0} + \frac{4 D^3 G_0}{(D+1)^2 W^2}$。

| 论文结论 | Lean 4 定理名（`ATG.Sunflower.*`） | 依赖公理（`#print axioms`） |
| :--- | :--- | :--- |
| 1D 精确投影恒等式、全维 $\rho \le 1/2$ 与效率上限 $1/72$（Theorem 2.1） | `interval_three_group_exact_identity` / `_pair_sum_bound`<br>`universal_three_group_tradeoff_and_ceiling` / `_efficiency_ceiling` | `[propext, Classical.choice, Quot.sound]` |
| 1 维不可能定理（$\rho \le 0$）与平移体上限 $\rho < 1/4$（Theorem 2.2） | `one_dim_sunflower_impossibility`<br>`three_translates_quarter_ceiling` | `[propext, Classical.choice, Quot.sound]` |
| 居中矩形精确界 $W < 4/3, \rho < 1/7$（Proposition 3.1） | `centered_rectangle_exact_feasibility_and_ceiling` | `[propext, Classical.choice, Quot.sound]` |
| 交替六边形精确几何、$\rho \to 1/3$、$b/a=7/5$ 全局最优与 3-花瓣界（Theorem 3.2） | `alternating_hexagon_exact_geometry` / `_surplus_and_gaps`<br>`_approaches_one_third` / `_global_efficiency_optimum`<br>`sunflower_exponential_bound_from_hexagon` | `[propext, Classical.choice, Quot.sound]` |
| 最优中半带 $c=1/4$、全锚点 $r \ge 4$ 间隙、$O(r^3\log r)$ 界与棱柱间隙（§4） | `middle_half_optimal_margin` / `planar_r_petal_full_anchor_gaps`<br>`planar_r_petal_harmonic_cost_and_r3_log_bound`<br>`simplex_prism_minkowski_pair_gap` | `[propext, Classical.choice, Quot.sound]` |
| Part II 半维符号码、球分离投影壁垒与多层锚点阶梯守恒律（§5） | `signed_code_wire_gap_and_optimal_T`<br>`ball_separation_quadratic_barrier`<br>`part2_anchor_ladder_conservation_law` | `[propext, Classical.choice, Quot.sound]` |

---

## 一、原创研究（Paper V）：欧氏与算术张量几何视角下的二元哥德巴赫猜想——精确谱阈值、覆盖等价性与三重形式化结构障碍定理

> **100% 无条件原创研究（零伪证明、零隐含假设）**：正面剖析能否用欧氏/算术张量几何（ATG）证明二元哥德巴赫猜想（$2N = p_1 + p_2$），一方面建立对径反射能量恒等式、配对 $2$-张量 Frobenius 秩公式、Eratosthenes 素数覆盖充要等价（附 $2N \le 1000$ 零公理内核验证）及例外集方差下界，另一方面严格证明并形式化了**三重独立结构障碍定理**（圆法 50% 能量壁垒 vs. 三元谱隙充分性、Selberg–ATG 奇偶镜像同余不可区分壁垒、对径椭圆体覆盖与无平方因子半素数零 `abc` 缺陷壁垒），精确刻画未来任何基于 ATG 的哥德巴赫证明必须同时跨越的数学边界。

- 📄 **独立学术论文 PDF（作者：`liyunyi`，10 页 AMS 排版）**：[`paper/goldbach_tensor_barriers.pdf`](paper/goldbach_tensor_barriers.pdf)（源码见 [`paper/goldbach_tensor_barriers.tex`](paper/goldbach_tensor_barriers.tex)）
- 💻 **Lean 4 形式化源码**：[`ATG/GoldbachTensorBarrier.lean`](ATG/GoldbachTensorBarrier.lean)（1,995 行零依赖纯 Lean 4，16 条新核心定理，全量通过内核公理审计）

### 核心数学突破

1. **对径反射能量恒等式、配对 $2$-张量与覆盖充要等价（Theorems 2.1–2.4）**：
   - 在对径反射 $\sigma(x) = (M - x) \bmod M$ 下，$R_f(M) = \|f_+\|_2^2 - \|f_-\|_2^2 = 2\|f_+\|_2^2 - \|f\|_2^2$；二元哥德巴赫成立当且仅当偶部能量严格超过总能量的一半；对称配对矩阵 $(B_f)_{x,y} = f(x)f(y)\mathbf{1}_{x+y \equiv 0}$ 对 $\{0,1\}$-示性函数满足 $\|B_f\|_F^2 = R_f(M)$。
   - 对任意 $n \ge 4$，证明二元哥德巴赫成立**当且仅当**小素数整除分支族 $C_q = \{p \le n - 2 \text{ 素数} : q^2 \le n - p,\; q \mid (n - p)\}$ 无法覆盖全部素数 $p \le n - 2$；并用对数深度二分树在 Lean 4 内核中直接验证了全部偶数 $4 \le 2k \le 1000$。
2. **结构障碍 I（圆法精确 50% 能量壁垒 vs. 三元哥德巴赫谱隙充分性，Theorems 3.1–3.5）**：
   - 在任意 $\sigma$-对角化正交谱下，对**任意**优弧/劣弧划分 $\mathfrak{M} \sqcup \mathfrak{m}$，精确证明二元三角不等式下界恒等于 $\mathcal{M}_2 - \mathcal{E}_2 = 2 E_{\mathfrak{M}, +} - \|\hat{f}\|_2^2$，其严格为正**当且仅当** $\sigma$-偶优弧占据总 Parseval $L^2$ 能量的 $50\%$ 以上——对任意劣弧 $\ell^\infty$ 上界（含 GRH 与最优平方根抵消）**完全免疫**。
   - 形成鲜明对照：对三元和 $R_3 = \sum \hat{f}_k^3$，只要存在劣弧 $\ell^\infty$ 上界 $\eta$ 满足 $\eta \|\hat{f}\|_2^2 < \mathcal{M}_3$ 即严格迫使 $R_3 > 0$。同时给出加性能量覆盖界 $(\sum f)^4 \le |S|\,E(f)$ 与例外集精确方差界 $|\mathcal{E}_{\mathrm{exc}}|\mu^2 \le \sum_{E_0}(R_f - \mu)^2$。
3. **结构障碍 II（Selberg–ATG 奇偶镜像同余不可区分壁垒，Theorems 4.1–4.3）**：
   - 对**任意**奇数 $Q \ge 1$（如任意奇素数阶乘 $3\cdot 5\cdot 7\cdots q_{\max}$）、任意与 $Q$ 互素的奇数 $p \ge 7$ 及 $M = 2kpQ$，显式构造非负奇偶镜像伪素数权重 $\tilde{w}(x) = \mathbf{1}_{p \nmid x}(1 + \chi_p(x \bmod p)) w(x)$，严格证明：
     - **二元哥德巴赫恒为零**：$R_{\tilde{w}}^{(2)}(M) = 0$；
     - **全部 $d \mid Q$ 模同余类精确不可区分**：对一切 $d \mid Q$ 与剩余类 $a \bmod d$，$p\sum_{x \equiv a \pmod d} \tilde{w}(x) = (p - 1)\sum_{x \equiv a \pmod d} w(x)$；
     - **三元哥德巴赫严格为正**：对同一 $\tilde{w}$（取 Eratosthenes $Q$-筛权重 $w_Q$），恒有 $R_{\tilde{w}}^{(3)}(M) \ge 8 > 0$。
4. **结构障碍 III（对径椭圆体示性上限、次可加覆盖壁垒与无平方因子零 `abc` 缺陷，Theorems 5.1–5.3）**：
   - 任意希尔伯特空间中的示性分支范数恒受制于 $\|v_r(P)\|_2 \le |C_r|$；任意覆盖 $\bigcup C_r = U$ 均可构造性细化为不交线束划分 $\sum |D_r| = |U| \le \sum |C_r|$，阻断一切次可加欧氏/Strassen 线束张量价格；对一切偶数 $2N \ge 6$ 与陈氏 $P_2$ 无平方因子半素数配对 $2N - p = q_1 q_2$，严格证明 $\operatorname{rad}(p(2N - p)) = p(2N - p) > 2N$，故 $2N < \operatorname{rad}(p(2N - p)\cdot 2N)$，其 `abc` 质量严格小于 $1$，对 `EffectiveABC` 与 ATG 阿代尔根缺陷引擎完全不可见。

| 论文结论 | Lean 4 定理名（`ATG.Goldbach.*`） | 依赖公理（`#print axioms`） |
| :--- | :--- | :--- |
| 对径反射能量恒等式、偶部主导充要性与配对 Frobenius 范数（Theorems 2.1–2.2） | `goldbach_antipodal_energy_identity`<br>`goldbach_iff_even_energy_dominates`<br>`goldbach_pairing_matrix_frobenius_eq` | `[propext, Quot.sound]` |
| Eratosthenes 素数覆盖等价与 $2N \le 1000$ 内核验证（Theorems 2.3–2.4） | `goldbach_iff_not_covered_by_small_primes`<br>`goldbach_verified_up_to_1000` | `[propext, Classical.choice, Quot.sound]` |
| 谱表示、二元圆法 50% 能量壁垒与三元谱隙充分性（Theorems 3.1–3.3） | `goldbach_spectral_representation`<br>`binary_circle_method_exact_barrier`<br>`ternary_spectral_gap_sufficiency` | `[propext, Quot.sound]`<br>`[propext, Classical.choice, Quot.sound]` |
| 加性能量覆盖下界与例外集方差界（Theorems 3.4–3.5） | `goldbach_sumset_coverage_cauchy_schwarz`<br>`goldbach_exceptional_set_variance_bound` | `[propext, Classical.choice, Quot.sound]`<br>`[propext, Quot.sound]` |
| Selberg–ATG 奇偶镜像：二元恒零 / 全部 $d \mid Q$ 同余不可区分 / 三元严格为正（Theorems 4.1–4.3） | `selberg_parity_mirror_zero_binary_goldbach`<br>`selberg_parity_mirror_congruence_indistinguishable`<br>`selberg_parity_mirror_ternary_positive` | `[propext, Classical.choice, Quot.sound]` |
| 椭圆体示性上限、次可加覆盖壁垒与无平方因子零 `abc` 缺陷（Theorems 5.1–5.3） | `atg_elliptope_indicator_ceiling`<br>`atg_subadditive_covering_barrier`<br>`goldbach_semiprime_zero_abc_defect` | `[propext, Classical.choice, Quot.sound]` |

---

## 二、原创研究（Paper IV）：普适维数坍缩、加权 $2$-分支完备分类、半正定对偶与 Bent 函数 $2$-设计压缩定理（Zenodo DOI `10.5281/zenodo.25320395`）

> **100% 无条件原创定理（零 `abc`/ERH/Schanuel 依赖）**：在任意加权切分系统 $(L, m, w, M)$ 上一次性解决四个核心结构公开问题——证明任意维希尔伯特空间最优配置恒可精确坍缩至 $D \le \min(m, L)$ 维；给出任意 $L$ 线束加权 $2$-分支系统的精确充要闭式阈值区域；建立 Delorme–Poljak 半正定对偶与对称 $(L, s, \lambda)$-BIBD 线性压缩恒等式并证明 Fano 平面 $PG(2, 2)$ 是唯一亚临界有限射影平面；构造无穷 Sylvester–Hadamard $2$-设计族并用 Maiorana–McFarland Bent 特征向量确立 $1\text{D}$ 精确极小极大阈值 $2^m - 1$，揭示“指数 Johnson 方案无界 $\Theta(\sqrt{L})$ 乘法分离 vs. 线性 $2$-设计精确加性缺口 $1$”的深刻几何二分现象。

- 🏛️ **Zenodo 预印本永久 DOI**：[`10.5281/zenodo.25320395`](https://doi.org/10.5281/zenodo.25320395)（所有版本概念 DOI：[`10.5281/zenodo.25320394`](https://doi.org/10.5281/zenodo.25320394)）
- 📄 **独立学术论文 PDF（作者：`liyunyi`，14 页 AMS 排版）**：[`paper/dimension_collapse_and_designs.pdf`](paper/dimension_collapse_and_designs.pdf)（源码见 [`paper/dimension_collapse_and_designs.tex`](paper/dimension_collapse_and_designs.tex)）
- 💻 **Lean 4 形式化源码**：[`ATG/DimensionCollapseAndDesigns.lean`](ATG/DimensionCollapseAndDesigns.lean)（3,158 行零依赖纯 Lean 4，16 条新核心定理，全量通过内核公理审计）

### 核心数学突破

1. **普适精确维数坍缩定理（$D \le \min(m, L)$，Theorems 1.1 & 2.4–2.6）**：
   - 对**任意**非负加权切分系统 $(L, m, w, M)$ 与**任意维**希尔伯特空间单位球面配置 $P \in (S^{D-1})^L$，通过完全构造性的 Gram–Schmidt 下三角正交化、下三角正对角前代求解与二次球面射线抬升，显式构造出 $\tilde{P} \in (S^{\min(m,L)-1})^L$，使得**全部 $m$ 路切分范数同时满足** $\|\tilde{v}_r\|_2 \ge \|v_r\|_2$（直接回答 Feng `arXiv:2612.21913` §20.1 的环境维数问题）。
2. **任意 $L$ 线束加权 $2$-分支系统完备充要分类（Theorems 1.2 & 3.1–3.2）**：
   - 将 $L$ 条线束按 $(M_{1,\ell}, M_{2,\ell}) \in \{-1, 0, +1\}^2$ 划分为同号共享 $W_{++}$、异号共享 $W_{+-}$、分支 $1$ 私有 $W_{10}$、分支 $2$ 私有 $W_{01}$ 四类权重和，证明任意维希尔伯特空间存在配置满足 $\|v_1\|_2 > \rho_1$ 且 $\|v_2\|_2 > \rho_2$，**当且仅当**存在二维单位圆配置 $P \in (S^1)^L$，**当且仅当**
     $$\rho_1 < W_{++} + W_{+-} + W_{10},\quad \rho_2 < W_{++} + W_{+-} + W_{01},\quad (\rho_1 - W_{10})_+^2 + (\rho_2 - W_{01})_+^2 < 2(W_{++}^2 + W_{+-}^2).$$
3. **Delorme–Poljak 半正定对偶、对称 BIBD 线性压缩与 Fano 平面唯一性（Theorems 1.3 & 4.1–4.4）**：
   - 建立普适对角半正定对偶证书定理；证明任意对称 $(L, s, \lambda)$-BIBD（仅需 $m = L$ 条**线性数量**竞争切分）满足与指数级 Johnson 方案完全同构的精确三相变恒等式：
     $$(L - 1)\sum_{r=1}^L \|v_r(P)\|_2^2 = 4Ls(L - s) + \bigl((L - 2s)^2 - L\bigr)\|\Sigma\|_2^2.$$
   - 对所有有限射影平面 $PG(2, q)$（$q \ge 2$），判别式精确分解为 $\Delta = q(q + 1)(q^2 - 3q + 1)$，严格证明 **Fano 平面 $PG(2, 2)$（$L = 7, s = 3$）是全体射影平面中唯一的亚临界平面**（$1\text{D}$ 上限 $1$ vs. 正 $6$-单纯形全局最优 $2\sqrt{2}$），一切 $q \ge 3$ 的射影平面皆坍缩回 $1\text{D}$。
4. **无穷 Sylvester–Hadamard $2$-设计压缩与 Maiorana–McFarland Bent 函数精确 $1\text{D}$ 阈值（Theorems 1.4 & 5.1–5.4）**：
   - 删除 $H_{2^k}$ 第 $0$ 行与第 $0$ 列得到无穷 $m = L = 2^k - 1$ 对称 $2$-设计族 $S_k$，恒满足 $\sum_{r=1}^{2^k-1} \|v_r(P)\|_2^2 + \|\Sigma\|_2^2 = 2^k(2^k - 1)$，正 $(2^k - 2)$-单纯形一致达到 $\|v_r\|_2 = 2^{k/2} = \sqrt{L + 1}$。
   - 对一切偶数 $k = 2m \ge 2$，归纳证明 Kronecker 幂 Bent 向量 $(1, 1, 1, -1)^{\otimes m}$ 是 $H_{4^m}$ 对应特征值 $+2^m$ 的精确特征向量，进而确立精确 $1\text{D}$ 极小极大阈值：
     $$\max_{p \in \{\pm 1\}^{4^m - 1}} \min_{1 \le r \le 4^m - 1} |v_r(p)| = 2^m - 1 \quad\text{vs.}\quad \text{希尔伯特全局最优 } 2^m$$
     （即**精确加性缺口 $1$**，与指数级 Johnson 方案的无界 $\Theta(\sqrt{L})$ 乘法分离形成尖锐对比）。

| 论文结论 | Lean 4 定理名（`ATG.Universal.*`） | 依赖公理（`#print axioms`） |
| :--- | :--- | :--- |
| 构造性 Gram–Schmidt / 前代求解 / 球面射线抬升（Lemmas 2.1–2.3） | `gram_schmidt_triangular` / `triangular_forward_solve` / `sphere_ray_lift` | 标准内核公理 |
| 普适维数坍缩 $D \le m$、$D \le L$、$D \le \min(m, L)$（Theorems 2.4–2.6） | `universal_dimension_collapse_to_m` / `_to_L` / `_min_m_L` | `[propext, Classical.choice, Quot.sound]` |
| 加权 $2$-分支系统希尔伯特必要性与 $S^1$ 充分性（Theorems 3.1–3.2） | `two_bank_hilbert_necessity` / `two_bank_planar_sufficiency` | `[propext, Classical.choice, Quot.sound]` |
| Delorme–Poljak 半正定对偶证书（Theorem 4.1） | `delorme_poljak_sdp_duality` | `[propext, Quot.sound]` |
| 对称 $(L, s, \lambda)$-BIBD 精确希尔伯特恒等式（Theorem 4.2） | `symmetric_bibd_exact_hilbert_identity` | `[propext, Quot.sound]` |
| Fano 平面 $PG(2, 2)$ 唯一亚临界性与 $1\text{D}$ vs. $6$-单纯形分离（Theorems 4.3–4.4） | `fano_plane_unique_subcritical_projective_plane`<br>`fano_plane_1d_ceiling_vs_simplex` | `[propext, Quot.sound]`<br>`[propext, Classical.choice, Quot.sound]` |
| 无穷 Sylvester $2$-设计恒等式与单纯形达成（Theorems 5.1–5.2） | `sylvester_design_exact_hilbert_identity`<br>`sylvester_design_simplex_exact_norm` | `[propext, Quot.sound]`<br>`[propext, Classical.choice, Quot.sound]` |
| Maiorana–McFarland Bent 特征向量与精确 $1\text{D}$ 阈值 $2^m - 1$（Theorems 5.3–5.4） | `maiorana_mcfarland_bent_eigenvector`<br>`sylvester_design_bent_exact_threshold` | `[propext, Quot.sound]`<br>`[propext, Classical.choice, Quot.sound]` |

---

## 三、原创研究（Paper III）：Johnson 方案精确三相变定理与无界 $\Theta(\sqrt{L})$ 维数分离（Zenodo DOI `10.5281/zenodo.25317851`）

> **彻底攻克一般非正交常权切分族 $\mathcal{J}(L, s)$（全部 $m = \binom{L}{s}$ 路竞争分支）的任意维希尔伯特空间全局最优配置问题**：将此前孤立的 $L=3, s=1$ 维数跃迁推广至全体整数参数平面 $(L \ge 2, 0 \le s \le L)$，建立精确的普适希尔伯特能量恒等式、完整的三相变几何相图（亚临界正单纯形带 / 临界紧框架不变线 / 超临界 1 维坍缩带），并在平衡半切分 $L = 2q, s = q$ 上证明高维与 1 维之间存在**无界 $\Theta(\sqrt{L})$ 倍**维数分离。

- 🏛️ **Zenodo 预印本永久 DOI**：[`10.5281/zenodo.25317851`](https://doi.org/10.5281/zenodo.25317851)（所有版本概念 DOI：[`10.5281/zenodo.25317850`](https://doi.org/10.5281/zenodo.25317850)）
- 📄 **独立学术论文 PDF（作者：`liyunyi`，11 页 AMS 排版）**：[`paper/johnson_phase_transition.pdf`](paper/johnson_phase_transition.pdf)（源码见 [`paper/johnson_phase_transition.tex`](paper/johnson_phase_transition.tex)）
- 💻 **Lean 4 形式化源码**：[`ATG/JohnsonPhaseTransition.lean`](ATG/JohnsonPhaseTransition.lean)（约 1,760 行零依赖纯 Lean 4，13 条新核心定理，全量通过内核公理审计）

### 核心数学突破

1. **Johnson 方案普适希尔伯特空间精确恒等式（Theorem 1.1）**：
   - 对任意 $L \ge 2$ 条单位权对径线束、任意切分权重 $0 \le s \le L$ 与全部 $m = \binom{L}{s}$ 个常权竞争切分（$M_{S,\ell} = -1$ 若 $\ell \in S$，否则 $+1$），记质心向量 $\Sigma = \sum_{\ell=1}^L p_\ell \in \mathbb{R}^D$。对**任意维数 $D \ge 1$ 及任意单位球面配置 $P \in (S^{D-1})^L$**，恒成立精确代数恒等式：
     $$L(L - 1)\sum_{S \in \binom{[L]}{s}} \|v_S(P)\|_2^2 = \binom{L}{s}\Bigl[4 L s (L - s) + \bigl((L - 2s)^2 - L\bigr)\|\Sigma\|_2^2\Bigr].$$
2. **完整三相变几何相图（Theorem 1.2，判别式 $\Delta(L, s) = (L - 2s)^2 - L$）**：
   - **亚临界平衡带（$(L - 2s)^2 < L$）**：全局希尔伯特最优均方能量为 $\dfrac{4s(L-s)}{L-1} > (L - 2s)^2$，当且仅当 $\Sigma = 0$ 时取等；由嵌入 $\mathbb{R}^L$ 的闭式**中心化正 $(L-1)$-单纯形** $(p_\ell^{\mathrm{simp}})_j = (L\delta_{j,\ell} - 1)/\sqrt{L(L-1)}$ 在全部 $\binom{L}{s}$ 路切分上**同时一致达到精确等号**（将此前 $L=3$ 正三角形定理作为特例纳入统一相图）。
   - **临界不变线（$(L - 2s)^2 = L$，无穷二次族 $L = t^2, s = t(t \pm 1)/2, t \ge 2$）**：总平方能量 $\sum_S \|v_S(P)\|_2^2 = \binom{L}{s} L$ **对任意维希尔伯特空间中的所有配置完全不变**（此时 Johnson 切分矩阵构成精确紧框架 $M^\top M = \binom{L}{s} I_L$），1 维共线配置与正 $(L-1)$-单纯形精确打平于 $\|v_S\|_2 = t = \sqrt{L}$。
   - **超临界非平衡带（$(L - 2s)^2 > L$）**：高维几何失去全部增益，全局希尔伯特最优值**完全坍缩回 1 维**，$\sum_S \|v_S(P)\|_2^2 \le \binom{L}{s}(L - 2s)^2$，由 1 维共线配置 $p_1 = \dots = p_L = 1$ 在所有分支上一致取等。
3. **平衡半切分（$L = 2q, s = q$）的无界 $\Theta(\sqrt{L})$ 维数分离与指数级 $\binom{2q}{q}$-分支不可分解（Theorems 1.3–1.4）**：
   - **普适 1 维常数上限 $\le 2$**：对任意 $q \ge 1$ 与任意 1 维配置 $p \in \{\pm 1\}^{2q}$，构造性选取 $b = \lfloor a/2 \rfloor$ 个 $+1$ 与 $q - b$ 个 $-1$ 组成平衡切分 $S \in \binom{[2q]}{q}$，必有 $|v_S(p)| = |2a - 4b| \in \{0, 2\} \le 2$。
   - **高维正 $(2q-1)$-单纯形一致超越 $\sqrt{L}$**：正 $(2q-1)$-单纯形在全部 $\binom{2q}{q} \sim \frac{4^q}{\sqrt{\pi q}}$ 路竞争分支上同时达到 $\|v_S\|_2^2 = \frac{4q^2}{2q - 1} > 2q = L$，与 1 维最优值拉开无界 $\Theta(\sqrt{L})$ 倍差距，并直接对接对径椭圆体定理给出任意域上的指数级分支不可分解与 ATG 固定模 Frobenius 误差收敛至 $1$。

| 论文结论 | Lean 4 定理名（`ATG.Johnson.*`） | 依赖公理（`#print axioms`） |
| :--- | :--- | :--- |
| 双吸收组合恒等式 & 切分计数（Lemma 2.1） | `johnson_double_absorption`<br>`subsetsOfSize_length` / `count_pair_coords` | `[propext, Quot.sound]` / `[propext]` |
| 非对角符号相关精确求和（Lemma 2.2） | `johnson_off_diag_sum` | `[propext, Quot.sound]` |
| Johnson 方案普适希尔伯特恒等式（Theorem 1.1） | `johnson_exact_hilbert_identity` | `[propext, Quot.sound]` |
| 亚临界全局上界 & 正 $(L-1)$-单纯形闭式达成（Theorem 1.2(i)） | `johnson_subcritical_optimality`<br>`regular_simplex_exact_bank_norm` | `[propext, Quot.sound]`<br>`[propext, Classical.choice, Quot.sound]` |
| 临界不变线 $L = t^2$ 普适不变性（Theorem 1.2(ii)） | `johnson_critical_invariance` | `[propext, Classical.choice, Quot.sound]` |
| 超临界 1 维坍缩 & 共线配置达成（Theorem 1.2(iii)） | `johnson_supercritical_1d_collapse`<br>`collinear_1d_exact_bank_norm` | `[propext, Classical.choice, Quot.sound]`<br>`[propext, Quot.sound]` |
| 平衡半切分 1 维普适上限 $\le 2$ & 单纯形超越 $\sqrt{L}$（Theorem 1.3） | `balanced_halfcut_1d_universal_ceiling`<br>`balanced_halfcut_simplex_exceeds_sqrtL` | `[propext, Quot.sound]`<br>`[propext, Classical.choice, Quot.sound]` |
| 指数级 $\binom{L}{s}$ 路分支端到端不可分解（Theorem 1.4） | `johnson_simplex_elliptope_impossibility` | `[propext, Classical.choice, Quot.sound]` |

---

## 四、原创研究（Paper II）：对径椭圆体定理、Bessel–Parseval 全局最优性与指数级 Walsh–Hadamard 竞争分支（Zenodo DOI `10.5281/zenodo.25313109`）

> **零 `abc` 黑盒，直接回答 Feng (`arXiv:2612.21913`, §20.1) 的“多路竞争分支最优几何配置”公开问题**。在更一般的加权图匹配与任意 $m$ 路切分矩阵 $M \in \{-1, 0, +1\}^{m \times L}$ 上，将 OpenAI 欧氏/算术张量几何与半正定椭圆体 $\mathcal{E}_L = \{G \succeq 0 : G_{\ell\ell} = 1\}$ 直接对接，不仅给出普遍的多项式不可分解下界，还证明了任意维希尔伯特空间下的**精确全局最优性**与**严格维数跃迁**。

- 🏛️ **Zenodo 预印本永久 DOI**：[`10.5281/zenodo.25313109`](https://doi.org/10.5281/zenodo.25313109)
- 📄 **独立学术论文 PDF（作者：`liyunyi`）**：[`paper/elliptope_crossing.pdf`](paper/elliptope_crossing.pdf)（源码见 [`paper/elliptope_crossing.tex`](paper/elliptope_crossing.tex)）
- 💻 **Lean 4 形式化源码**：[`ATG/ElliptopeCrossing.lean`](ATG/ElliptopeCrossing.lean)（约 1,450 行零依赖纯 Lean 4，14 条新核心定理，全量通过内核公理审计）

### 核心数学突破

1. **普适多项式 Steiner 收缩与对径椭圆体不可分解定理（Theorem 1.1）**：
   - 对任意 $L$ 条加权线束（权重 $w_1, \dots, w_L > 0$）、任意 $m$ 路带符号切分矩阵 $M \in \{-1, 0, +1\}^{m \times L}$ 与任意对径单位球面配置 $P = (p_1, \dots, p_L) \in (S^{D-1})^L$（Gram 相关矩阵 $G = P^\top P \in \mathcal{E}_L$），令 $v_r(P) = \sum_\ell w_\ell M_{r,\ell} p_\ell$。
   - 基于纯多项式恒等式 $(1 - at + \frac{1}{2}t^2)^2 - (1 - 2at + t^2) = (at - \frac{1}{2}t^2)^2 \ge 0$（对所有 $a \in [-1,1], t \in [0,1]$ 成立 $\sqrt{1 - 2at + t^2} \le 1 - at + \frac{1}{2}t^2$），只要 $\rho_r < \|v_r(P)\|_2 = \sqrt{((M W_{\mathrm{diag}}) G (M W_{\mathrm{diag}})^\top)_{rr}}$ 对所有 $r$ 成立，即得显式线性价格缺口 $H(Y(n)) - H(X) \ge \gamma_{\min} n - W(S)\log_2 m$，排除任意域上的精确 $m$ 路分解；且任意对径配置恒满足原点汇聚余项 $\chi(0) = 0$，经多维 ATG 固定模张量幂放大迫使相对 Frobenius 误差趋于 $1$。
2. **正交切分族的 Bessel–Parseval 精确充要性与全局最优性（Theorem 1.2）**：
   - 对任意满足 $M M^\top = L I_m$ 的正交切分矩阵，由 $\mathbb{R}^L$ 上的 Bessel 不等式证明：**在任意维希尔伯特空间中，任何对径配置均满足 $\sum_{r=1}^m \|v_r(P)\|_2^2 \le L^2$**；反之，对开超球面 $\sum_{r=1}^m \rho_r^2 < L^2$ 内任意点均可显式构造 $S^{m-1}$ 上的单位配置。从而彻底证明 $\mathcal{R}(M, \mathbf{1}) = \{\rho : \sum \rho_r^2 < L^2\}$ 是精确充要刻画。
3. **无穷族 Sylvester–Walsh Hadamard 指数级竞争分支（Corollary 1.3）**：
   - 在 Lean 4 中从零递归构造任意阶 $2^s \times 2^s$ 的 Sylvester–Walsh 矩阵 $H_s$ 并归纳证明 $H_s H_s^\top = 2^s I_{2^s}$：在 $2^{s+1}$ 个节点上**同时控制全部 $m = 2^s$ 路竞争分支**（比超立方体的 $s+1$ 路多出指数倍），沿对角线相对 $\ell_1$-单纯形实现**指数级 $2^{s/2}$ 倍**分离。
4. **非正交 $L = 3$ 单纯形切分的严格 $1\text{D} \to 2\text{D}$ 维数跃迁与全局最优性（Theorem 1.4）**：
   - 对 $M = J_3 - 2I_3$（$3$ 线束、$6$ 节点），证明：任意 1 维配置恒有 $\min_r |v_r| = 1$（纯内核无公理 `decide`）；2 维正三角形配置精确翻倍至 $\|v_1\|_2 = \|v_2\|_2 = \|v_3\|_2 = 2$（$\sum \|v_r\|_2^2 = 12 > 9 = L^2$）；由四项平行四边形恒等式 $\sum_{r=1}^3 \|v_r\|_2^2 + \|p_1 + p_2 + p_3\|_2^2 = 12$ 证明 $2$ 是**任意维希尔伯特空间的全局上确界**。

| 论文结论 | Lean 4 定理名（`ATG.Elliptope.*`） | 依赖公理（`#print axioms`） |
| :--- | :--- | :--- |
| 普适多项式 Steiner 不等式（Lemma 2.1） | `universal_steiner_poly_bound` | `[propext, Classical.choice, Quot.sound]` |
| 单路闭式 Steiner 节省（Proposition 2.2） | `elliptope_bank_steiner_saving` | `[propext, Classical.choice, Quot.sound]` |
| 任意切分精确不可分解 & 模双误差下界（Theorem 1.1） | `elliptope_exact_impossibility`<br>`elliptope_modular_error_floor` | `[propext, Classical.choice, Quot.sound]` |
| 正交切分 Bessel 不等式与全局最优性（Theorem 1.2(i)） | `bessel_inequality_orthogonal_cuts`<br>`orthogonal_cuts_hilbert_optimality` | `[propext, Classical.choice, Quot.sound]` |
| 正交切分超球面构造充分性（Theorem 1.2(ii)） | `orthogonal_cuts_hypersphere_sufficiency` | `[propext, Classical.choice, Quot.sound]` |
| 无穷 Sylvester–Walsh 家族正交性与充要刻画（Corollary 1.3） | `walsh_orthogonal`<br>`walsh_exponential_banks_characterization` | `[propext, Quot.sound]`<br>`[propext, Classical.choice, Quot.sound]` |
| 非正交 $L=3$ 单纯形切分 $1\text{D}$ 上限 / $2\text{D}$ 正三角形 / 全局最优（Theorem 1.4） | `odd_cycle_1d_ceiling`<br>`odd_cycle_2d_equilateral_witness`<br>`odd_cycle_global_hilbert_optimality` | **无公理**（纯内核 `decide`）<br>`[propext, Classical.choice, Quot.sound]`<br>`[propext, Quot.sound]` |

---

## 五、原创研究（Paper I）：高维超立方体对径交叉定理（Zenodo DOI `10.5281/zenodo.25311870`）

> **零 `abc` 黑盒**：本部分完全不使用 `EffectiveABC` 猜想，而是**直接深入调用 OpenAI 欧氏/算术张量几何的内部核心机制**——$\mathbb{R}^k$ 空间张量定价（Euclidean tensor prices）、$2k$ 个内部 Steiner 节点线束收缩、超立方体高斯平均宽度闭式 $W(Q_k) = 2\sum_{r=1}^k c_r$、直和 `soft_W` 法则，以及多维 ATG 双误差稳定性与固定模张量幂放大。

- 🏛️ **Zenodo 预印本永久 DOI**：[`10.5281/zenodo.25311870`](https://doi.org/10.5281/zenodo.25311870)（所有版本概念 DOI：[`10.5281/zenodo.25311869`](https://doi.org/10.5281/zenodo.25311869)）
- 📄 **独立学术论文 PDF**：[`paper/hypercube_crossing.pdf`](paper/hypercube_crossing.pdf)（源码见 [`paper/hypercube_crossing.tex`](paper/hypercube_crossing.tex)）
- 💻 **Lean 4 形式化源码**：[`ATG/HypercubeCrossing.lean`](ATG/HypercubeCrossing.lean)（约 1,400 行纯零依赖 Lean 4，通过 `OrderedSqrtField` 抽象实域接口实现零全局公理证明）

### 核心问题与突破（推广 Naslund 交叉问题 & Feng `arXiv:2612.21913` Theorem 14.3 至任意维度 $k \ge 2$）

在 $k$ 维超立方体 $Q_k = \{\pm c_1\} \times \cdots \times \{\pm c_k\} \subset \mathbb{R}^k$ 的 $2^k$ 个顶点上，定义**对径交叉张量** $Y_k(n)$（在 $2^{k-1}$ 对对径顶点之间各布设一条 $n$ 比特恒等线束，字母表大小 $d = 2^n$），并考虑跨 $k$ 个坐标二分切分的 $k$ 路竞争分解和 $X = \sum_{r=1}^k X^{(r)}$（第 $r$ 路矩阵秩宽度 $m_r \le 2^{\rho_r n}$）。

- **为何传统矩阵秩下界彻底失效**：任意一路 $j \neq r$ 哪怕仅取**单个秩-1 项**（$m_j = 1$），在另一坐标切分 $r$ 下也能打满 $Y_k(n)$ 的全秩 $d^{2^{k-1}}$。
- **主定理 A（任意域上的精确 $k$ 路不可分解超球面阈值）**：只要宽度指数严格位于 $k$ 维超球面内部
  $$\sum_{r=1}^{k} \rho_r^2 < 4^{k-1} \qquad \Bigl(\text{归一化 }\alpha_r = \frac{\rho_r}{2^{k-1}},\; \sum_{r=1}^k \alpha_r^2 < 1\Bigr),$$
  通过完全显式闭式松弛量 $\varepsilon = \dfrac{1 - \sum \alpha_r^2}{2\sum \alpha_r + k + 2} \in (0, 1)$ 与 $2k$ 个凸包内 Steiner 节点 $\pm \varepsilon e_r$，对每一路均成立精确多项式收缩恒等式
  $$\sqrt{R^2 - 2 c_r \varepsilon + \varepsilon^2} + \alpha_r \varepsilon \le R - \frac{\varepsilon^2}{2},$$
  给出线性于 $n$ 的欧氏价格缺口 $H(Y_k(n)) - H(X) \ge 2^{k-1}\varepsilon^2 n - W(Q_k)\log_2 k$（其中精确高斯平均宽度 $W(Q_k) = 2\sum_{r=1}^k c_r$）。当 $n > W(Q_k)\log_2 k / (2^{k-1}\varepsilon^2)$ 时，**在任意域 $\mathbb{F}$ 上均不存在精确 $k$ 路分解**（仅依赖 OpenAI 论文 1 在 $\mathbb{R}^k$ 上的无条件欧氏张量定价）。
- **主定理 B（原点汇聚余项恒为零与多维双误差模放大）**：在任意维度 $k \ge 2$ 下，超立方体在原点的汇聚余项恒等消失：
  $$\chi(Q_k) = \sum_{\sigma \in \{\pm 1\}^k} \|v_\sigma - 0\|\, n - 2^k R n = 0,$$
  从而 OpenAI 多维模比较定理（`atg_main.tex` Theorem 8.1，在 $k=2$ 时无条件成立，在 $k \ge 3$ 时以模谱 $k$-平坦的存在性为显式前提）中的两项超额惩罚 $K_L = K_G = 0$ 全部消去。进一步在固定模 $q \ge 1$ 下做 $m$ 次张量幂放大，得到 $\alpha_m \ge t_m - \dfrac{\Delta\log_2 3}{\Lambda_n - \Delta\log_2 m}$，当 $b/q$ 有界时迫使最优相对 Frobenius 误差 $\epsilon \to 1$。
- **$\sqrt{k}$ 倍指数分离与 $\binom{k}{2}$ 条大圆弧紧致性**：
  - 相比 $\ell_1$-单纯形 $\sum \rho_r < 2^{k-1}$，超球面沿平衡对角线 $\rho_1 = \dots = \rho_k$ 给出严格 **$\sqrt{k}$ 倍**指数突破（且正象限体积比呈超指数增长），如 $k=2$ 的 $(6/5,6/5)$、$k=3$ 的 $(2,2,2)$、$k=4$ 的 $(3,3,3,3)$、$k=5$ 的 $(7,7,7,7,7)$ 均已由 Lean 内核无公理验证。
  - 通过将 $Q_k$ 粗粒化至 $Q_2$，超球面在全部 $\binom{k}{2}$ 条坐标大圆弧 $\rho_i^2 + \rho_j^2 = 4^{k-1}$ 上渐近紧致；$k \ge 3$ 球面内部点的精确构造作为开放问题提出。

### Lean 4 形式化定理清单（`ATG/HypercubeCrossing.lean`）

| 论文结论 | Lean 4 定理名（`ATG.Hypercube.*`） | 依赖公理（`#print axioms`） |
| :--- | :--- | :--- |
| 闭式严格球内配置（$\varepsilon$ 构造） | `exists_strict_ball_placement` | `[propext, Classical.choice, Quot.sound]` |
| 显式单位超球面配置 $\hat{c} \in S^{k-1}$ | `unit_sphere_placement` | `[propext, Classical.choice, Quot.sound]` |
| 精确多项式 Steiner 线束节省 | `steiner_wire_saving` | `[propext, Classical.choice, Quot.sound]` |
| 单位球面精确最优 Steiner 界（Lagrange 恒等式） | `optimal_steiner_unit_sphere` | `[propext, Classical.choice, Quot.sound]` |
| 线性欧氏价格缺口 & 任意域精确不可分解定理 | `hypercube_price_gap`<br>`hypercube_exact_impossibility` | `[propext, Classical.choice, Quot.sound]` |
| 多维 ATG 双误差下界 & 端到端模下界 | `hypercube_modular_error_floor`<br>`hypercube_end_to_end_modular_floor` | `[propext, Classical.choice, Quot.sound]` |
| 固定模张量幂误差放大定理 | `hypercube_tensor_power_amplification` | `[propext, Classical.choice, Quot.sound]` |
| 维度 $k=2,3,4,5$ 超出 $\ell_1$-单纯形具体见证 | `witness_beyond_simplex_k2..k5` | **无公理**（纯内核 `decide`） |
| 任意维度 $k \ge 2$ 普适超越 $\ell_1$-单纯形定理 | `exists_beyond_simplex_for_all_k` | `[propext, Quot.sound]` |

---

## 六、配套成果：基于 ATG `EffectiveABC` 的四项显式丢番图推论

本部分以纯自然数（Pure `Nat`）、零外部依赖 Lean 4，将 OpenAI 已形式化的 `EffectiveABC` 推进至四项未被 `openai/math` 覆盖的经典丢番图推论，给出完全显式封闭整数界（详见论文 [`paper/paper.pdf`](paper/paper.pdf)）。

> **透明说明**：本部分四项结论遵循经典 `abc ⇒ Diophantine` 逻辑路线，将 OpenAI 的 `EffectiveABCAt r K`（即 $c^r \le K^r \operatorname{rad}(abc)^{r+1}$）作为显式定理前提参数传入，旨在提供零依赖、全显式、可机检的 Lean 4 丢番图界实现。

| # | 问题 | 核心显式定量界 | Lean 4 定理名 | 依赖公理 |
| :-: | :--- | :--- | :--- | :--- |
| **1** | **有效 Fermat–Catalan**（补全含指数 2 情形） | $c^k \le K_{1/83}^{83}$；全坐标 $< K_{1/83}^{83}$ | [`ATG.effective_fermat_catalan`](ATG/FermatCatalan.lean) | `[propext, Quot.sound]` |
| **2** | **有效广义 & 经典 Pillai**（含 `formal-conjectures` #1766） | $A x^m \le K_{1/11}^{11} A^{12} B^{12} C^{23}$；经典 $x^m \le K_{1/11}^{11} C^{23}$ | [`ATG.effective_generalized_pillai`](ATG/Pillai.lean)<br>[`ATG.effective_classical_pillai`](ATG/Pillai.lean) | `[propext, Classical.choice, Quot.sound]` |
| **3** | **有效弱 Hall**（无需互质前提） | 对任意 $r \ge 6$：$x^{r-5} \le 2^{r+1} K_{1/r}^{2r}\, |x^3 - y^2|^{2r+2}$ | [`ATG.effective_weak_hall`](ATG/Hall.lean) | `[propext, Quot.sound]` |
| **4** | **有效无穷多非 Wieferich 素数** | 令 $n = K_{1/2}^4 a^6 (N!)^3 + 1$，存在 $N < p < a^n$ 非 Wieferich | [`ATG.effective_nonWieferich_gt`](ATG/NonWieferich.lean)<br>[`ATG.infinitely_many_nonWieferich_primes`](ATG/NonWieferich.lean) | `[propext, Classical.choice, Quot.sound]` |

---

## 七、仓库结构 / Repository Layout

```text
.
├── lean-toolchain               # leanprover/lean4:v4.33.1
├── lakefile.toml                # 零外部依赖纯 Lean 4 工程配置
├── ATG.lean                     # 顶层模块入口
├── ATG/
│   ├── GoldbachTensorBarrier.lean       # 【最新原创 V】哥德巴赫 × ATG 精确谱阈值、覆盖等价与三重形式化结构障碍定理
│   ├── DimensionCollapseAndDesigns.lean # 【原创 IV】普适维数坍缩、2-分支完备分类、SDP 对偶、对称 BIBD/Fano 唯一性与 Bent 函数 2-设计压缩
│   ├── JohnsonPhaseTransition.lean      # 【原创 III】Johnson 方案三相变定理、正 (L-1)-单纯形全局最优与无界 Θ(√L) 维数分离
│   ├── ElliptopeCrossing.lean           # 【原创 II】对径椭圆体定理、Bessel–Parseval 全局最优、Walsh–Hadamard 指数级分支与 1D→2D 维数跃迁
│   ├── HypercubeCrossing.lean           # 【原创 I】k 维超立方体对径交叉定理（内部 ATG 几何引擎）
│   ├── Arithmetic.lean                  # 1,160+ 行从零构建的纯自然数数论基础库
│   ├── FermatCatalan.lean               # Hurwitz 间隙引理 + 有效 Fermat–Catalan
│   ├── Pillai.lean                      # 有效广义 & 经典 Pillai
│   ├── Hall.lean                        # 有效弱 Hall（无互质前提）
│   └── NonWieferich.lean                # 有效无穷多非 Wieferich 素数
├── Check.lean                           # 全量 90 条核心定理 #print axioms 审计脚本
├── paper/
│   ├── goldbach_tensor_barriers.tex     # 【最新论文 V】哥德巴赫 × ATG 精确谱阈值与三重结构障碍 LaTeX 源码（作者：liyunyi）
│   ├── goldbach_tensor_barriers.pdf     # 【最新论文 V】编译生成的 10 页 AMS 学术论文 PDF（作者：liyunyi）
│   ├── dimension_collapse_and_designs.tex # 【论文 IV】维数坍缩与 2-设计压缩 LaTeX 源码（作者：liyunyi）
│   ├── dimension_collapse_and_designs.pdf # 【论文 IV】编译生成的 14 页 AMS 学术论文 PDF（作者：liyunyi）
│   ├── johnson_phase_transition.tex       # 【论文 III】Johnson 方案三相变定理 LaTeX 源码（作者：liyunyi）
│   ├── johnson_phase_transition.pdf       # 【论文 III】编译生成的 11 页 AMS 学术论文 PDF（作者：liyunyi）
│   ├── elliptope_crossing.tex             # 【论文 II】对径椭圆体与 Walsh–Hadamard 定理 LaTeX 源码（作者：liyunyi）
│   ├── elliptope_crossing.pdf             # 【论文 II】编译生成的 8 页 AMS 学术论文 PDF（作者：liyunyi）
│   ├── hypercube_crossing.tex             # 【论文 I】k 维超立方体超球面交叉定理 LaTeX 源码
│   ├── hypercube_crossing.pdf             # 【论文 I】编译生成的 AMS 学术论文 PDF
│   ├── paper.tex                          # 【配套论文】四项有效丢番图推论 LaTeX 源码
│   └── paper.pdf                          # 【配套论文】配套论文 PDF
└── LICENSE                                # MIT License
```

---

## 八、本地一键复现验证 / Reproduce Locally

确保本机已安装 [`elan`](https://github.com/leanprover/elan)（自动匹配 `leanprover/lean4:v4.33.1`，零 Mathlib 依赖，数秒完成编译与全量公理审计）：

```bash
lake build && lake env lean Check.lean
```

所有 90 条导出定理均仅依赖 Lean 4 内核标准公理（`[propext, Classical.choice, Quot.sound]`、`[propext, Quot.sound]` 或零公理），零 `sorryAx`、零自定义 `axiom`、零 `Lean.ofReduceBool`。

---

## 九、学术引用 / Citation

```bibtex
@misc{liyunyi2026universal,
  author       = {liyunyi},
  title        = {Universal Dimension Collapse, Complete 2-Bank Classification, Semidefinite Duality, and Bent-Function 2-Design Compression in Euclidean and Arithmetic Tensor Geometry},
  month        = dec,
  year         = 2026,
  publisher    = {Zenodo},
  version      = {1.0.0},
  doi          = {10.5281/zenodo.25320395},
  url          = {https://doi.org/10.5281/zenodo.25320395}
}

@misc{liyunyi2026johnson,
  author       = {liyunyi},
  title        = {The Johnson-Scheme Phase Transition in Euclidean and Arithmetic Tensor Geometry: Exact Three-Regime Hilbert-Space Optimality and Unbounded $\sqrt{L}$ Dimension Separation},
  month        = dec,
  year         = 2026,
  publisher    = {Zenodo},
  version      = {1.0.0},
  doi          = {10.5281/zenodo.25317851},
  url          = {https://doi.org/10.5281/zenodo.25317851}
}

@misc{liyunyi2026elliptope,
  author       = {liyunyi},
  title        = {The Antipodal Elliptope Theorem: Semidefinite Geometry, Walsh--Hadamard Optimality, and Exact Thresholds for Arbitrary $m$-Way Competing Tensor Factorizations},
  month        = dec,
  year         = 2026,
  publisher    = {Zenodo},
  version      = {1.0.0},
  doi          = {10.5281/zenodo.25313109},
  url          = {https://doi.org/10.5281/zenodo.25313109}
}

@misc{liyunyi2026hypercube,
  author       = {liyunyi},
  title        = {Hypersphere Width Thresholds for $k$-Way Competing Tensor Factorizations via Euclidean and Arithmetic Tensor Geometry},
  month        = dec,
  year         = 2026,
  publisher    = {Zenodo},
  version      = {1.0.0},
  doi          = {10.5281/zenodo.25311870},
  url          = {https://doi.org/10.5281/zenodo.25311870}
}
```
