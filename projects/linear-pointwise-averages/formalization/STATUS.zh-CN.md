# 完整形式化检查点

**已完成：完整主定理及弱混合极限公式通过 Lean 4.35.0 内核检查和传递公理审计。**
本结论明确相对于 `EXTERNAL_INPUTS.json` 中登记的已发表外部输入。

作者：Zhuowen Guo, Zongrui Hu, Renhui Wan, Rongzhong Xiao, and Shuhao Zhang。

最终验收状态：`complete_relative_to_published_inputs`；退出码：`0`。
统一验收启动时间（UTC）：`2026-12-12T04:10:35.084097+00:00`。

精确定理为 `LinearPointwiseFull.mainTheorem` 和
`LinearPointwiseFull.weakMixingLimit`，证明文件为
[`MainTheorem.lean`](LinearPointwiseFull/MainTheorem.lean)。
`MainStatement.lean` 的原始锁定哈希未变。

| 项目 | 结果 |
|---|---|
| 完整目标证书 | 两个原始目标均通过 |
| 工程模块 | 228 个，另有总入口；全部构建通过 |
| 公开具名声明 | 1992 个，审计覆盖完整 |
| 传递公理检查 | 1993 项，未经登记公理 0 项 |
| 主定理外部输入 | 12 项已发表结果的明确登记 |
| 弱混合公式外部输入 | 13 项，包括 Bergelson $L^2$ 极限定理 |
| 禁用证明逃逸 | `sorry` / `admit` / `sorryAx` / `native_decide` 均未出现 |

没有剩余的主定理证明缺口。尚可继续的独立工作是将登记的经典外部公理逐项替换为
相同类型的 Lean 定理；这不属于当前授权验收口径下的缺口。

详见 [完整验收报告](checks/verification_status.json)、
[最终证书输出](checks/full_certificate.log)、[中文说明](README.zh-CN.md)
及 [外部输入登记](EXTERNAL_INPUTS.json)。
