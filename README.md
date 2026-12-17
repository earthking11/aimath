# aimath — Original Research & Formalized Theorems in Euclidean and Arithmetic Tensor Geometry (Lean 4 Verified)

**基于 OpenAI “欧氏 / 算术张量几何（Euclidean & Arithmetic Tensor Geometry, ATG）” 的原创高维超球面交叉定理与数论形式化验证（零依赖纯 Lean 4 `v4.33.1`）**

[![DOI Paper I](https://zenodo.org/badge/DOI/10.5281/zenodo.25313109.svg)](https://doi.org/10.5281/zenodo.25313109)
[![DOI Paper II](https://zenodo.org/badge/DOI/10.5281/zenodo.25311870.svg)](https://doi.org/10.5281/zenodo.25311870)
[![Lean 4](https://img.shields.io/badge/Lean-v4.33.1-blue.svg)](https://lean-lang.org/)
[![Axioms](https://img.shields.io/badge/Axioms-Core%20Only%20(Zero%20sorry)-brightgreen.svg)](Check.lean)
[![Paper I](https://img.shields.io/badge/Paper%20I-Antipodal%20Elliptope%20PDF-purple.svg)](paper/elliptope_crossing.pdf)
[![Paper II](https://img.shields.io/badge/Paper%20II-Hypercube%20Crossing%20PDF-red.svg)](paper/hypercube_crossing.pdf)
[![Paper III](https://img.shields.io/badge/Paper%20III-Effective%20ABC%20PDF-orange.svg)](paper/paper.pdf)

---

## 一、最新原创研究（Paper I）：对径椭圆体定理、Bessel–Parseval 全局最优性与指数级 Walsh–Hadamard 竞争分支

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

## 二、原创研究（Paper II）：高维超立方体对径交叉定理（Zenodo DOI `10.5281/zenodo.25311870`）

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

## 三、配套成果（Paper III）：基于 ATG `EffectiveABC` 的四项显式丢番图推论

本部分以纯自然数（Pure `Nat`）、零外部依赖 Lean 4，将 OpenAI 已形式化的 `EffectiveABC` 推进至四项未被 `openai/math` 覆盖的经典丢番图推论，给出完全显式封闭整数界（详见论文 [`paper/paper.pdf`](paper/paper.pdf)）。

> **透明说明**：本部分四项结论遵循经典 `abc ⇒ Diophantine` 逻辑路线，将 OpenAI 的 `EffectiveABCAt r K`（即 $c^r \le K^r \operatorname{rad}(abc)^{r+1}$）作为显式定理前提参数传入，旨在提供零依赖、全显式、可机检的 Lean 4 丢番图界实现。

| # | 问题 | 核心显式定量界 | Lean 4 定理名 | 依赖公理 |
| :-: | :--- | :--- | :--- | :--- |
| **1** | **有效 Fermat–Catalan**（补全含指数 2 情形） | $c^k \le K_{1/83}^{83}$；全坐标 $< K_{1/83}^{83}$ | [`ATG.effective_fermat_catalan`](ATG/FermatCatalan.lean) | `[propext, Quot.sound]` |
| **2** | **有效广义 & 经典 Pillai**（含 `formal-conjectures` #1766） | $A x^m \le K_{1/11}^{11} A^{12} B^{12} C^{23}$；经典 $x^m \le K_{1/11}^{11} C^{23}$ | [`ATG.effective_generalized_pillai`](ATG/Pillai.lean)<br>[`ATG.effective_classical_pillai`](ATG/Pillai.lean) | `[propext, Classical.choice, Quot.sound]` |
| **3** | **有效弱 Hall**（无需互质前提） | 对任意 $r \ge 6$：$x^{r-5} \le 2^{r+1} K_{1/r}^{2r}\, |x^3 - y^2|^{2r+2}$ | [`ATG.effective_weak_hall`](ATG/Hall.lean) | `[propext, Quot.sound]` |
| **4** | **有效无穷多非 Wieferich 素数** | 令 $n = K_{1/2}^4 a^6 (N!)^3 + 1$，存在 $N < p < a^n$ 非 Wieferich | [`ATG.effective_nonWieferich_gt`](ATG/NonWieferich.lean)<br>[`ATG.infinitely_many_nonWieferich_primes`](ATG/NonWieferich.lean) | `[propext, Classical.choice, Quot.sound]` |

---

## 四、仓库结构 / Repository Layout

```text
.
├── lean-toolchain               # leanprover/lean4:v4.33.1
├── lakefile.toml                # 零外部依赖纯 Lean 4 工程配置
├── ATG.lean                     # 顶层模块入口
├── ATG/
│   ├── ElliptopeCrossing.lean   # 【最新原创 I】对径椭圆体定理、Bessel–Parseval 全局最优、Walsh–Hadamard 指数级分支与 1D→2D 维数跃迁
│   ├── HypercubeCrossing.lean   # 【原创 II】k 维超立方体对径交叉定理（内部 ATG 几何引擎）
│   ├── Arithmetic.lean          # 1,160+ 行从零构建的纯自然数数论基础库
│   ├── FermatCatalan.lean       # Hurwitz 间隙引理 + 有效 Fermat–Catalan
│   ├── Pillai.lean              # 有效广义 & 经典 Pillai
│   ├── Hall.lean                # 有效弱 Hall（无互质前提）
│   └── NonWieferich.lean        # 有效无穷多非 Wieferich 素数
├── Check.lean                   # 全量 45 条核心定理 #print axioms 审计脚本
├── paper/
│   ├── elliptope_crossing.tex   # 【最新论文 I】对径椭圆体与 Walsh–Hadamard 定理 LaTeX 源码（作者：liyunyi）
│   ├── elliptope_crossing.pdf   # 【最新论文 I】编译生成的 8 页 AMS 学术论文 PDF（作者：liyunyi）
│   ├── hypercube_crossing.tex   # 【论文 II】k 维超立方体超球面交叉定理 LaTeX 源码
│   ├── hypercube_crossing.pdf   # 【论文 II】编译生成的 AMS 学术论文 PDF
│   ├── paper.tex                # 【论文 III】四项有效丢番图推论 LaTeX 源码
│   └── paper.pdf                # 【论文 III】配套论文 PDF
└── LICENSE                      # MIT License
```

---

## 五、本地一键复现验证 / Reproduce Locally

确保本机已安装 [`elan`](https://github.com/leanprover/elan)（自动匹配 `leanprover/lean4:v4.33.1`，零 Mathlib 依赖，数秒完成编译与全量公理审计）：

```bash
lake build && lake env lean Check.lean
```

所有 45 条导出定理均仅依赖 Lean 4 内核标准公理（`[propext, Classical.choice, Quot.sound]`、`[propext, Quot.sound]` 或零公理），零 `sorryAx`、零自定义 `axiom`、零 `Lean.ofReduceBool`。

---

## 六、学术引用 / Citation

```bibtex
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
