# aimath — Original Research & Formalized Theorems in Euclidean and Arithmetic Tensor Geometry (Lean 4 Verified)

**基于 OpenAI “欧氏 / 算术张量几何（Euclidean & Arithmetic Tensor Geometry, ATG）” 的原创高维超球面交叉定理与数论形式化验证（零依赖纯 Lean 4 `v4.33.1`）**

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25311870.svg)](https://doi.org/10.5281/zenodo.25311870)
[![Lean 4](https://img.shields.io/badge/Lean-v4.33.1-blue.svg)](https://lean-lang.org/)
[![Axioms](https://img.shields.io/badge/Axioms-Core%20Only%20(Zero%20sorry)-brightgreen.svg)](Check.lean)
[![Paper I](https://img.shields.io/badge/Paper%20I-Hypercube%20Crossing%20PDF-red.svg)](paper/hypercube_crossing.pdf)
[![Paper II](https://img.shields.io/badge/Paper%20II-Effective%20ABC%20PDF-orange.svg)](paper/paper.pdf)

---

## 一、主打原创研究：高维超立方体对径交叉定理（直接使用 ATG 内部几何引擎）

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

## 二、配套成果：基于 ATG `EffectiveABC` 的四项显式丢番图推论

本部分以纯自然数（Pure `Nat`）、零外部依赖 Lean 4，将 OpenAI 已形式化的 `EffectiveABC` 推进至四项未被 `openai/math` 覆盖的经典丢番图推论，给出完全显式封闭整数界（详见论文 [`paper/paper.pdf`](paper/paper.pdf)）。

> **透明说明**：本部分四项结论遵循经典 `abc ⇒ Diophantine` 逻辑路线，将 OpenAI 的 `EffectiveABCAt r K`（即 $c^r \le K^r \operatorname{rad}(abc)^{r+1}$）作为显式定理前提参数传入，旨在提供零依赖、全显式、可机检的 Lean 4 丢番图界实现。

| # | 问题 | 核心显式定量界 | Lean 4 定理名 | 依赖公理 |
| :-: | :--- | :--- | :--- | :--- |
| **1** | **有效 Fermat–Catalan**（补全含指数 2 情形） | $c^k \le K_{1/83}^{83}$；全坐标 $< K_{1/83}^{83}$ | [`ATG.effective_fermat_catalan`](ATG/FermatCatalan.lean) | `[propext, Quot.sound]` |
| **2** | **有效广义 & 经典 Pillai**（含 `formal-conjectures` #1766） | $A x^m \le K_{1/11}^{11} A^{12} B^{12} C^{23}$；经典 $x^m \le K_{1/11}^{11} C^{23}$ | [`ATG.effective_generalized_pillai`](ATG/Pillai.lean)<br>[`ATG.effective_classical_pillai`](ATG/Pillai.lean) | `[propext, Classical.choice, Quot.sound]` |
| **3** | **有效弱 Hall**（无需互质前提） | 对任意 $r \ge 6$：$x^{r-5} \le 2^{r+1} K_{1/r}^{2r}\, |x^3 - y^2|^{2r+2}$ | [`ATG.effective_weak_hall`](ATG/Hall.lean) | `[propext, Quot.sound]` |
| **4** | **有效无穷多非 Wieferich 素数** | 令 $n = K_{1/2}^4 a^6 (N!)^3 + 1$，存在 $N < p < a^n$ 非 Wieferich | [`ATG.effective_nonWieferich_gt`](ATG/NonWieferich.lean)<br>[`ATG.infinitely_many_nonWieferich_primes`](ATG/NonWieferich.lean) | `[propext, Classical.choice, Quot.sound]` |

---

## 三、仓库结构 / Repository Layout

```text
.
├── lean-toolchain               # leanprover/lean4:v4.33.1
├── lakefile.toml                # 零外部依赖纯 Lean 4 工程配置
├── ATG.lean                     # 顶层模块入口
├── ATG/
│   ├── HypercubeCrossing.lean   # 【主打原创】k 维超立方体对径交叉定理（内部 ATG 几何引擎）
│   ├── Arithmetic.lean          # 1,160+ 行从零构建的纯自然数数论基础库
│   ├── FermatCatalan.lean       # Hurwitz 间隙引理 + 有效 Fermat–Catalan
│   ├── Pillai.lean              # 有效广义 & 经典 Pillai
│   ├── Hall.lean                # 有效弱 Hall（无互质前提）
│   └── NonWieferich.lean        # 有效无穷多非 Wieferich 素数
├── Check.lean                   # 全量 31 条核心定理 #print axioms 审计脚本
├── paper/
│   ├── hypercube_crossing.tex   # 【主打论文】k 维超立方体超球面交叉定理 LaTeX 源码
│   ├── hypercube_crossing.pdf   # 【主打论文】编译生成的 AMS 学术论文 PDF
│   ├── paper.tex                # 配套论文：四项有效丢番图推论 LaTeX 源码
│   └── paper.pdf                # 配套论文 PDF
└── LICENSE                      # MIT License
```

---

## 四、本地一键复现验证 / Reproduce Locally

确保本机已安装 [`elan`](https://github.com/leanprover/elan)（自动匹配 `leanprover/lean4:v4.33.1`，零 Mathlib 依赖，数秒完成编译与全量公理审计）：

```bash
lake build && lake env lean Check.lean
```

所有 31 条导出定理均仅依赖 Lean 4 内核标准公理（`[propext, Classical.choice, Quot.sound]`、`[propext, Quot.sound]` 或零公理），零 `sorryAx`、零自定义 `axiom`、零 `Lean.ofReduceBool`。

---

## 五、学术引用 / Citation

```bibtex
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
