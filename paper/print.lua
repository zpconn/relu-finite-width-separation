-- Native theorem and figure environments retain the numbering in the reader.
local function raw(s) return pandoc.RawBlock('latex', s) end
local function latex(inlines)
  return pandoc.write(pandoc.Pandoc{pandoc.Plain(inlines)}, 'latex-smart', {wrap_text='none'}):gsub('%s+$','')
end
function Div(el)
  if not el.classes:includes('headline-theorem') then return end
  local n, title = el.attributes.number, el.attributes.title
  local opening = '\\begin{papertheorem}[{' .. title .. '}]\\checkstatement{' .. n .. '}' ..
      '\\label{' .. el.identifier .. '}\\label{theorem-' .. n .. '}' ..
      '\\bookmark[dest=papertheorem.' .. n .. ',level=2]{Theorem ' .. n .. '. ' .. title .. '}'
  el.content:insert(1,raw(opening))
  el.content:insert(raw('\\end{papertheorem}'))
  return el.content
end
function Figure(el)
  local image = el.content[1].content[1]
  assert(image.t == 'Image' and image.src:match('^figures/[%w-]+%.png$'), 'Unexpected figure asset')
  local cap = latex(el.caption.long[1].content)
  local n, title = cap:match('^Figure (%d+)%. (.*)$')
  assert(n and title,'Expected a numbered caption')
  return raw('\\begin{figure}[H]\\centering\n\\includegraphics[width=\\linewidth]{' .. image.src ..
      '}\n\\caption{' .. title .. '}\\label{figure-' .. n .. '}\n\\end{figure}')
end
